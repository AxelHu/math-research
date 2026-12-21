import PairedEntropy.Gram

/-! The multiplicity in a small cluster follows from actual half-open cube labels in any dimension. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {E I K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalised vectors may have arbitrary translations before the
half-open unit cube is read. These translations are common to the family. -/
def squareCode {d : ℕ} (offset : Fin d → ℝ) (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin d → ℤ := fun a => ⌊B * x a + offset a⌋

/-- For another choice of orthonormal coordinates this label estimate
suffices. The chart is not assumed to be one-to-one away from S. -/
def Grid (S : Finset I) (x : I → E) (B : ℝ) (d : ℕ) : Prop :=
  ∃ label : I → Fin d → ℤ, Set.InjOn label ↑S ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ a, |(label i a:ℝ)-label j a| ≤ 1+B*dist (x i) (x j)

theorem euclidean_grid {d : ℕ} {S : Finset I} {x : I → EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hb : 0 ≤ B) (offset : Fin d → ℝ)
    (hi : Set.InjOn (fun i => squareCode offset B (x i)) ↑S) : Grid S x B d := by
  refine ⟨_,hi,?_⟩
  intro i _ j _ a
  refine (floor_error _ _).trans ?_
  rw [add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_nonneg hb,dist_eq_norm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show |x i a-x j a| ≤ ‖x i - x j‖ by
      simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x i-x j) a) hb)

variable {S A : Finset I} {d : ℕ} {x : I → E} {B t : ℝ}

omit [InnerProductSpace ℝ E] in
theorem grid_count (G : Grid S x B d) (ha : A ⊆ S) (hn : A.Nonempty)
    (ht : 0 ≤ t) (hc : tight A x B t) :
    (A.card:ℝ) ≤ (2*(2+t))^d := by
  obtain ⟨label,hi,hd⟩ := G
  obtain ⟨z,hz⟩ := hn
  let U := Icc ⌊-(1+t)⌋ ⌊1+t⌋
  have hu (i : A) (a : Fin d) : label i.val a - label z a ∈ U := by
    have h : |((label i.val a - label z a : ℤ):ℝ)| ≤ 1+t := by
      rw [Int.cast_sub]
      exact (hd _ (ha i.property) _ (ha hz) _).trans
        (add_le_add le_rfl (hc _ i.property _ hz))
    have h₁ := Int.floor_mono (abs_le.mp h).1
    have h₂ := Int.floor_mono (abs_le.mp h).2
    rw [Int.floor_intCast] at h₁ h₂
    exact mem_Icc.mpr ⟨h₁,h₂⟩
  let c : A → Fin d → U := fun i a => ⟨_,hu i a⟩
  have hh : Function.Injective c := by
    intro i j he
    refine Subtype.ext (hi (ha i.property) (ha j.property) ?_)
    funext a
    exact sub_left_inj.mp (congrArg Subtype.val (congrFun he a))
  have hsize := Fintype.card_le_of_injective c hh
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hsize
  have hu' : (U.card:ℝ) ≤ 2*(2+t) :=
    (interval_card (show 0 ≤ 1+t by positivity)).trans_eq (by ring)
  exact (show (A.card:ℝ) ≤ (U.card:ℝ)^d by exact_mod_cast hsize).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' _)

end PairedEntropy
