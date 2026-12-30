module
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Successive digits for a group code

The successive-digit construction is Appendix A, Lemma A.4 of
*Arithmetic tensor geometry*. Here the current letter and the entire
previous prefix are arbitrary homomorphisms from the code. Left cosets
give a digit read from the letter alone, without a commutativity or
normality assumption.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Function
open scoped QuotientGroup

variable {C A B T : Type*}

/-- Two surjections with the same fibers give equally many labels. -/
theorem card_same_fibers {f : C → A} {g : C → B} (hf : Surjective f)
    (hg : Surjective g) (he : ∀ x y, f x = f y ↔ g x = g y) : Nat.card A = Nat.card B := by
  have hr := rightInverse_surjInv hf
  refine Nat.card_congr (Equiv.ofBijective (g ∘ surjInv hf) ⟨?_,?_⟩)
  · intro x y h
    exact (hr x).symm.trans (((he _ _).mpr h).trans (hr y))
  intro b
  obtain ⟨x,rfl⟩ := hg b
  exact ⟨f x,(he _ _).mp (hr (f x))⟩

variable [Group C] [Group A] [Group B] [Group T]

/-- For K ≤ A the digit records the offset from a section of A/K. -/
def offset (K : Subgroup A) (a : A) : K :=
  ⟨(QuotientGroup.mk a : A ⧸ K).out⁻¹ * a,
    QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk a : A ⧸ K))⟩

theorem offset_mul (K : Subgroup A) (a : A) (t : K) :
    offset K (a * t) = offset K a * t := by
  apply Subtype.ext
  simp only [offset,QuotientGroup.mk_mul_of_mem a t.property,Subgroup.coe_mul,mul_assoc]

theorem offset_separates {K : Subgroup A} {a b : A}
    (h : a⁻¹ * b ∈ K) (he : offset K a = offset K b) : a = b := by
  have hc : (QuotientGroup.mk a : A ⧸ K) = QuotientGroup.mk b := QuotientGroup.eq.mpr h
  have hd := congrArg Subtype.val he
  simp only [offset,hc] at hd
  exact mul_left_cancel hd

/-- The digit alphabet contains exactly the changes possible at a
fixed prefix. It is not required to be a direct summand. -/
def alphabet (p : C →* B) (l : C →* A) : Subgroup A := p.ker.map l

theorem letter_eq {p : C →* B} {l : C →* A} {x y : C} (hp : p x = p y)
    (hd : offset (alphabet p l) (l x) = offset (alphabet p l) (l y)) :
    l x = l y := by
  refine offset_separates ?_ hd
  refine Subgroup.mem_map.mpr ⟨x⁻¹ * y,MonoidHom.mem_ker.mpr ?_,by rw [map_mul,map_inv]⟩
  rw [map_mul,map_inv,hp,inv_mul_cancel]

/-- Every digit occurs after every feasible prefix. -/
theorem all_digits (p : C →* B) (l : C →* A) :
    Surjective (fun x => (p.rangeRestrict x,offset (alphabet p l) (l x))) := by
  rintro ⟨b,t⟩
  obtain ⟨x,rfl⟩ := p.rangeRestrict_surjective b
  let k := (offset (alphabet p l) (l x))⁻¹ * t
  obtain ⟨u,hu,he⟩ := Subgroup.mem_map.mp k.property
  refine ⟨x*u,Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    change p (x*u) = p x
    rw [map_mul,MonoidHom.mem_ker.mp hu,mul_one]
  change offset (alphabet p l) (l (x*u)) = t
  rw [map_mul,he,offset_mul]
  exact mul_inv_cancel_left _ _

/-- The prefix growth is an exact product, proved on the range rather
than by rounding a logarithmic increment. -/
theorem range_step (p : C →* B) (l : C →* A) (p' : C →* T)
    (he : ∀ x y, p' x = p' y ↔ p x = p y ∧ l x = l y) :
    Nat.card p'.range = Nat.card p.range * Nat.card (alphabet p l) := by
  rw [← Nat.card_prod]
  apply card_same_fibers p'.rangeRestrict_surjective (all_digits p l)
  intro x y
  rw [Prod.mk.injEq]
  have h₁ : p'.rangeRestrict x = p'.rangeRestrict y ↔ p' x = p' y := Subtype.ext_iff
  have h₂ : p.rangeRestrict x = p.rangeRestrict y ↔ p x = p y := Subtype.ext_iff
  rw [h₁,h₂,he]
  exact ⟨fun h => ⟨h.1,congrArg _ h.2⟩,fun h => ⟨h.1,letter_eq h.1 h.2⟩⟩

end PhasePrices.Line
