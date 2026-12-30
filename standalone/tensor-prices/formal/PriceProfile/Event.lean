module

public import PriceProfile.Restrict

/-!
# The event of one labeled cut per gap

There are as many cut coordinates as gaps. If the gaps are disjoint,
hitting every gap forces a bijection. The event indicator is the sum
of the labeled box indicators with no overlaps, including at endpoints.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {ι : Type*}

/-- Every half-open gap contains a cut. -/
def eachGap (a b : Point ι) : Set (Point ι) :=
  {z | ∀ i, ∃ j, z j ∈ Set.Ioc (a i) (b i)}

def DisjointGaps (a b : Point ι) : Prop :=
  ∀ i j t, t ∈ Set.Ioc (a i) (b i) → t ∈ Set.Ioc (a j) (b j) → i = j

variable [DecidableEq ι] [Fintype ι] {a b : Point ι}

omit [DecidableEq ι] in
theorem DisjointGaps.box {z : Point ι} (hd : DisjointGaps a b) :
    z ∈ eachGap a b ↔ ∃ π : Equiv.Perm ι, z ∈ outside (a ∘ π) (b ∘ π) [] := by
  constructor
  · intro hz
    choose f hf using (show ∀ i, ∃ j, z j ∈ Set.Ioc (a i) (b i) from hz)
    have hi : Injective f := by
      intro i j he
      exact hd i j (z (f i)) (hf i) (by rw [he]; exact hf j)
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    refine ⟨e.symm,fun i _ => ?_⟩
    have he : f (e.symm i) = i := e.apply_symm_apply i
    simpa only [he,comp_apply] using hf (e.symm i)
  rintro ⟨π,hπ⟩ i
  refine ⟨π.symm i,?_⟩
  simpa only [comp_apply,Equiv.apply_symm_apply] using hπ (π.symm i) (by simp)

omit [DecidableEq ι] [Fintype ι] in
theorem DisjointGaps.unique {z : Point ι} (hd : DisjointGaps a b) {π ρ : Equiv.Perm ι}
    (hπ : z ∈ outside (a ∘ π) (b ∘ π) []) (hρ : z ∈ outside (a ∘ ρ) (b ∘ ρ) []) :
    π = ρ := by
  apply Equiv.ext
  intro i
  exact hd _ _ (z i) (hπ i (by simp)) (hρ i (by simp))

theorem DisjointGaps.indicator_sum (hd : DisjointGaps a b) (G : FieldOn ι) (z : Point ι) :
    (eachGap a b).indicator G z =
      ∑ π : Equiv.Perm ι, clipped (a ∘ π) (b ∘ π) [] G z := by
  classical
  by_cases hz : z ∈ eachGap a b
  · obtain ⟨π,hπ⟩ := hd.box.mp hz
    rw [Set.indicator_of_mem hz,sum_eq_single_of_mem π (mem_univ π)]
    · exact (Set.indicator_of_mem hπ G).symm
    intro ρ _ hn
    exact Set.indicator_of_notMem (fun hρ => hn (hd.unique hρ hπ)) _
  rw [Set.indicator_of_notMem hz]
  exact (sum_eq_zero fun π _ =>
    Set.indicator_of_notMem (fun hπ => hz (hd.box.mpr ⟨π,hπ⟩)) _).symm

variable {L : List ι} {F G : FieldOn ι} {c d : ℝ}

/-- A single iterated integral of the event indicator times the signed
density equals the normalized sum over the labeled rectangles. -/
theorem Mixed.event (h : Mixed L F G) (hn : L.Nodup) (ha : L.toFinset = univ)
    (hd : DisjointGaps a b) (hab : ∀ i, c ≤ a i ∧ a i ≤ b i ∧ b i ≤ d) (base : Point ι) :
    rectangle (fun _ => c) (fun _ => d) L
      ((eachGap a b).indicator (fun z => ((Fintype.card ι).factorial : ℝ)⁻¹ * G z)) base =
      separated a b L G base := by
  let w := ((Fintype.card ι).factorial : ℝ)⁻¹
  have he : (eachGap a b).indicator (fun z => w * G z) =
      fun z => w * ∑ π : Equiv.Perm ι, clipped (a ∘ π) (b ∘ π) [] G z := by
    funext z
    rw [← hd.indicator_sum]
    by_cases hz : z ∈ eachGap a b
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
    rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,mul_zero]
  rw [he,rectangle_mul,h.clip_sum hn univ (fun π : Equiv.Perm ι => a ∘ π)
    (fun π => b ∘ π) (fun π _ i => hab (π i)),mul_sum,separated]
  exact sum_congr rfl fun π _ => by rw [clipped_full ha,rectangle_mul]

end PhasePrices.Profile
