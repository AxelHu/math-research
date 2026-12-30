module

public import PriceRectangle.Raw
public import PriceParity.Detection

/-! The phase comparison for any finite set of whole-word stations.
The permutation of each repeated letter initially acts on the entire
tuple and can mix the entries of the tuple. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {L : J → I → K} {f : Phase I X} {g : Phase I Y}

def observations (L : J → I → K) (x : R → I → X) (j : J) (r : R) : X :=
  Parity.read L j (x r)

omit [Fintype J] [Fintype R] in
theorem observe_axis (L : J → I → K) (i : R) (x : I → X) (t : J) :
    observations L (Pi.single i x) t = Pi.single i (Parity.read L t x) := by
  funext r
  by_cases h : r = i
  · subst r
    simp only [observations,Pi.single_eq_same]
  simp only [observations,Pi.single_eq_of_ne h,map_zero]

def Raw (R : Type*) [Fintype R] (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (u : R → ((I → X) ≃ (I → Y))) (s : J → ((R → X) ≃ (R → Y)))
    (a : R → Phase I X) (t : J → (R → X) → UnitAddCircle),
    (∀ x j, s j (observations L x j) = observations L (fun i => u i (x i)) j) ∧
    ∀ x : R → I → X, f (∑ i, x i) - g (∑ i, u i (x i)) =
      ∑ i, a i (x i) + ∑ j, t j (observations L x j)

def Corrects (L : J → I → K) (f : Phase I X) (g : Phase I Y)
    (P : R → (X ≃ₗ[K] Y)) (b : I → Y) : Prop :=
  ∃ (a : R → Phase I X) (t : J → (R → X) → UnitAddCircle),
    ∀ x : R → I → X, f (∑ i, x i) - g ((∑ i, P i ∘ x i) + b) =
      ∑ i, a i (x i) + ∑ j, t j (observations L x j)

/-- Each word map is independently affine. Restricting to a single
coordinate in the source obtains the needed readout function. -/
theorem Raw.affine (n : Normalized L) (h : Raw R L f g) :
    ∃ (P : R → (X ≃ₗ[K] Y)) (b : I → Y), Corrects L f g P b := by
  obtain ⟨u,s,a,t,hs,ht⟩ := h
  have he (i : R) (j : J) : ∃ d : X → Y,
      ∀ x, Parity.read L j (u i x) = d (Parity.read L j x) := by
    refine ⟨fun z => s j (Pi.single i z) i,fun x => ?_⟩
    change _ = s j (Pi.single i (Parity.read L j x)) i
    rw [← observe_axis,hs,observations,Pi.single_eq_same]
  choose P hP using fun i => n.affine (u i) (he i)
  refine ⟨P,∑ i, u i 0,a,t,fun x => ?_⟩
  have hw : (∑ i, u i (x i)) = (∑ i, P i ∘ x i) + ∑ i, u i 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => hP i _
  rw [← hw]
  exact ht x

variable {P : R → (X ≃ₗ[K] Y)} {b : I → Y}

/-- Put the translation on a single word. The resulting readout
permutations can be taken coordinatewise. -/
theorem Corrects.raw [Nonempty R] (h : Corrects L f g P b) : Raw R L f g := by
  obtain ⟨i⟩ := ‹Nonempty R›
  obtain ⟨a,t,ht⟩ := h
  let d : R → I → Y := Pi.single i b
  refine ⟨fun r => wordPerm (P r) (d r),
    fun j => Equiv.piCongrRight fun r =>
      (P r).toEquiv.trans (Equiv.addRight (Parity.read L j (d r))),
    a,t,?_,?_⟩
  · intro x j
    funext r
    exact (read_wordPerm (P r) (d r) (x r) j).symm
  · intro x
    have he : (∑ r, wordPerm (P r) (d r) (x r)) = (∑ r, P r ∘ x r) + b := by
      change (∑ r, (P r ∘ x r + d r)) = _
      rw [sum_add_distrib,sum_eq_single_of_mem i (mem_univ _) (f := d)]
      · rw [show d i = b from Pi.single_eq_same ..]
      · exact fun r _ hr => Pi.single_eq_of_ne hr _
    rw [he]
    exact ht x

theorem raw_iff [Nonempty R] (n : Normalized L) :
    Raw R L f g ↔ ∃ (P : R → (X ≃ₗ[K] Y)) (b : I → Y), Corrects L f g P b := by
  constructor
  · exact Raw.affine n
  · rintro ⟨P,b,h⟩
    exact h.raw

end PhasePrices.RecordArity
