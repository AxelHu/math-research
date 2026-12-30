module

public import PriceRectangle.Forcing
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Rectangular local gates and complex phases. The column index is
always the input. Both unitary identities are explicit, so there is
no prior identification of the source and target alphabets. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

def wave (t : UnitAddCircle) : ℂ := (t.toCircle : ℂ)

theorem wave_injective : Function.Injective wave :=
  fun _ _ h => AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

@[simp] theorem wave_zero : wave 0 = 1 := by
  simp [wave]

theorem wave_add (s t : UnitAddCircle) : wave (s+t) = wave s * wave t := by
  rw [wave,AddCircle.toCircle_add,Circle.coe_mul]
  rfl

theorem wave_sum {J : Type*} (s : Finset J) (t : J → UnitAddCircle) :
    wave (∑ j ∈ s, t j) = ∏ j ∈ s, wave (t j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,prod_insert hj,wave_add,ih]

theorem wave_ne_zero (t : UnitAddCircle) : wave t ≠ 0 :=
  Circle.coe_ne_zero _

theorem wave_star (t : UnitAddCircle) : wave t * star (wave t) = 1 := by
  change wave t * (starRingEnd ℂ) (wave t) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,wave,Circle.norm_coe]
  simp

theorem wave_of_unit {z : ℂ} (h : star z * z = 1) : ∃ t, wave t = z := by
  have hz := congrArg norm h
  rw [norm_mul,norm_star,norm_one] at hz
  have hn : ‖z‖ = 1 := (mul_self_eq_one_iff.mp hz).resolve_right
    (by have := norm_nonneg z; linarith)
  let a : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hn⟩
  obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective a
  rw [AddCircle.homeomorphCircle_apply] at ht
  exact ⟨t,congrArg (fun s : Circle => (s : ℂ)) ht⟩

structure Gate (A B : Type*) [Fintype A] [Fintype B] where
  M : Matrix B A ℂ
  col : Mᴴ * M = 1
  row : M * Mᴴ = 1

variable {A B : Type*} [Fintype A] [Fintype B]

theorem Gate.column (U : Gate A B) (a c : A) :
    ∑ b, star (U.M b a) * U.M b c = if a = c then 1 else 0 := by
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
    using congrArg (fun M : Matrix A A ℂ => M a c) U.col

theorem Gate.support (U : Gate A B) : Total (fun a b => U.M b a ≠ 0) := by
  constructor
  · intro a
    by_contra! h
    have e := U.column a a
    simp [h] at e
  · intro b
    by_contra! h
    have e := congrArg (fun M : Matrix B B ℂ => M b b) U.row
    simp [Matrix.mul_apply,h] at e

/-- With just one available output, the column value is a genuine phase. -/
theorem Gate.single_column (U : Gate A B) {a : A} {b : B}
    (h : ∀ c, U.M c a ≠ 0 → c = b) : ∃ t, wave t = U.M b a := by
  have e := U.column a a
  rw [ite_eq_left rfl,sum_eq_single_of_mem b (mem_univ _)] at e
  · exact wave_of_unit e
  · intro c _ hc
    rw [not_ne_iff.mp (mt (h c) hc),mul_zero]

def Gate.monomial (e : A ≃ B) (t : A → UnitAddCircle) : Gate A B where
  M := Matrix.of (fun b a => if e a = b then wave (t a) else 0)
  col := by
    ext a c
    rw [Matrix.mul_apply,Matrix.one_apply,sum_eq_single_of_mem (e a) (mem_univ _)]
    · by_cases h : a = c
      · subst c
        simp
        rw [mul_comm]
        exact wave_star _
      simp [h,Ne.symm h]
    · intro b _ hb
      simp [Ne.symm hb]
  row := by
    ext b d
    rw [Matrix.mul_apply,Matrix.one_apply,sum_eq_single_of_mem (e.symm b) (mem_univ _)]
    · by_cases h : b = d
      · subst d
        simp
        exact wave_star _
      simp [h]
    · intro a _ ha
      simp [show e a ≠ b from fun h => ha (e.eq_symm_apply.mpr h)]

theorem Gate.monomial_apply (e : A ≃ B) (t : A → UnitAddCircle) (b : B) (a : A) :
    (Gate.monomial e t).M b a = if e a = b then wave (t a) else 0 := rfl

/-- Independent column supports constrained to the diagonal force
both gates to follow the same permutation. -/
theorem common_permutation (U V : Gate A B)
    (h : ∀ a b c, U.M b a ≠ 0 → V.M c a ≠ 0 → b = c) :
    ∃ e : A ≃ B, (∀ a b, U.M b a ≠ 0 ↔ e a = b) ∧
      (∀ a b, V.M b a ≠ 0 ↔ e a = b) := by
  have hs (a : A) (b c : B) (hb : U.M b a ≠ 0) (hc : U.M c a ≠ 0) : b = c := by
    obtain ⟨d,hd⟩ := V.support.forward a
    exact (h a b d hb hd).trans (h a c d hc hd).symm
  have hi (a c : A) (b : B) (ha : U.M b a ≠ 0) (hc : U.M b c ≠ 0) : a = c := by
    by_contra hne
    have he := U.column a c
    rw [ite_eq_right hne,sum_eq_single_of_mem b (mem_univ _)] at he
    · exact mul_ne_zero (star_ne_zero.mpr ha) hc he
    · intro d _ hd
      have hz : U.M d a = 0 := by_contra fun ht => hd (hs a d b ht ha)
      rw [hz,star_zero,zero_mul]
  obtain ⟨e,he⟩ := U.support.graph (by
    intro a c b d ha hc
    constructor
    · rintro rfl
      exact hs _ _ _ ha hc
    · rintro rfl
      exact hi _ _ _ ha hc)
  refine ⟨e,he,fun a b => ?_⟩
  have hu : U.M (e a) a ≠ 0 := (he _ _).mpr rfl
  constructor
  · exact h a _ _ hu
  · obtain ⟨d,hd⟩ := V.support.forward a
    intro hb
    rwa [← hb,h a _ _ hu hd]

end PhasePrices.RecordUnitary
