import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar products in a relatively algebraically closed extension.
The proof uses a sum/intersection transformation and needs no choice of
local coordinates or regularity on the field. -/

namespace MovingExceptions

open Module Submodule

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Rank-nullity on a finite subspace of a possibly infinite extension. -/
theorem finite_rank_nullity {E Q : Type*} [AddCommGroup E] [Module F E]
    [AddCommGroup Q] [Module F Q] (T : E →ₗ[F] Q) (V : Submodule F E)
    [FiniteDimensional F V] :
    finrank F (V.map T) + finrank F (V ⊓ T.ker : Submodule F E) = finrank F V := by
  have h := (T.comp V.subtype).finrank_range_add_finrank_ker
  have hincl : (V ⊓ T.ker : Submodule F E) ≤ V := inf_le_left
  have hker := (comapSubtypeEquivOfLe hincl).finrank_eq
  rw [comap_inf, comap_subtype_self, top_inf_eq] at hker
  rwa [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, hker] at h

theorem finite_injection {E Q : Type*} [AddCommGroup E] [Module F E]
    [AddCommGroup Q] [Module F Q] (T : E →ₗ[F] Q) (V : Submodule F E)
    [FiniteDimensional F V] (hinj : ∀ x ∈ V, T x = 0 → x = 0) :
    finrank F (V.map T) = finrank F V := by
  have h : (V ⊓ T.ker : Submodule F E) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    simpa only [Submodule.mem_bot] using hinj x hx.1 hx.2
  have hr := finite_rank_nullity T V
  rw [h, finrank_bot, add_zero] at hr
  exact hr

theorem mul_rank (X : Submodule F K) [FiniteDimensional F X] {a : K} (ha : a ≠ 0) :
    finrank F (X.map (LinearMap.mulLeft F a)) = finrank F X := by
  apply finite_injection
  intro x _ hx
  exact (mul_eq_zero.mp hx).resolve_left ha

/-- If every scalar alignment meeting X lies inside X, all ratios
of nonzero members of Y are constants. -/
theorem stable_ratios (closed : ∀ a : K, IsIntegral F a → ∃ b : F, algebraMap F K b = a)
    (X Y : Submodule F K) [FiniteDimensional F X] [FiniteDimensional F Y]
    (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (stable : ∀ a : K, a ≠ 0 →
      (X ⊓ Y.map (LinearMap.mulLeft F a) : Submodule F K) ≠ ⊥ →
      Y.map (LinearMap.mulLeft F a) ≤ X) :
    finrank F Y ≤ 1 := by
  obtain ⟨y,hy,hy0⟩ := exists_mem_ne_zero_of_ne_bot hY
  have hspan : Y ≤ F ∙ y := by
    intro z hz
    have hi : IsIntegral F (z / y) := by
      apply isIntegral_of_smul_mem_submodule X hX
        ((Submodule.fg_iff_finiteDimensional X).mpr inferInstance)
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      have ham : x ∈ Y.map (LinearMap.mulLeft F (x / y)) := by
        exact mem_map.mpr ⟨y,hy,div_mul_cancel₀ x hy0⟩
      have hinter : (X ⊓ Y.map (LinearMap.mulLeft F (x / y)) : Submodule F K) ≠ ⊥ :=
        (Submodule.ne_bot_iff _).mpr ⟨x,⟨hx,ham⟩,hx0⟩
      apply stable (x / y) (div_ne_zero hx0 hy0) hinter
      refine mem_map.mpr ⟨z,hz,?_⟩
      simp only [LinearMap.mulLeft_apply, smul_eq_mul]
      ring
    obtain ⟨b,hb⟩ := closed _ hi
    apply mem_span_singleton.mpr
    exact ⟨b,by rw [Algebra.smul_def, hb, div_mul_cancel₀ _ hy0]⟩
  simpa only [finrank_span_singleton hy0] using finrank_mono hspan

theorem scalar_product_bound
    (closed : ∀ a : K, IsIntegral F a → ∃ b : F, algebraMap F K b = a)
    (X Y B : Submodule F K) [FiniteDimensional F X] [FiniteDimensional F Y]
    [FiniteDimensional F B] (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (prod : ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ B) :
    finrank F X + finrank F Y ≤ finrank F B + 1 := by
  induction d : finrank F Y using Nat.strong_induction_on generalizing X Y B with
  | h d ih =>
    by_cases stable : ∀ a : K, a ≠ 0 →
        (X ⊓ Y.map (LinearMap.mulLeft F a) : Submodule F K) ≠ ⊥ →
        Y.map (LinearMap.mulLeft F a) ≤ X
    · have hdim := stable_ratios closed X Y hX hY stable
      obtain ⟨y,hy,hy0⟩ := exists_mem_ne_zero_of_ne_bot hY
      have hin : X.map (LinearMap.mulLeft F y) ≤ B := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
        rw [LinearMap.mulLeft_apply,mul_comm]
        exact prod x hx y hy
      have hm := finrank_mono hin
      rw [mul_rank X hy0] at hm
      omega
    push Not at stable
    obtain ⟨a,ha,hi,hnot⟩ := stable
    let R := Y.map (LinearMap.mulLeft F a)
    have hlt : (X ⊓ R : Submodule F K) < R :=
      lt_of_le_not_ge inf_le_right (fun h => hnot (h.trans inf_le_left))
    have hsum : (X ⊔ R : Submodule F K) ≠ ⊥ :=
      fun h => hX (eq_bot_iff.mpr (le_sup_left.trans_eq h))
    have hmul : ∀ x ∈ X ⊔ R, ∀ y ∈ X ⊓ R, x * y ∈ B.map (LinearMap.mulLeft F a) := by
      intro x hx y hy
      obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hx
      obtain ⟨t,ht,he⟩ := mem_map.mp hw
      obtain ⟨z,hz,hz'⟩ := mem_map.mp hy.2
      refine mem_map.mpr ⟨v*z + y*t,B.add_mem (prod v hv z hz) (prod y hy.1 t ht),?_⟩
      rw [← he, ← hz']
      simp only [LinearMap.mulLeft_apply]
      ring
    have hdim := finrank_lt_finrank_of_lt hlt
    have he : finrank F R = finrank F Y := mul_rank Y ha
    have step := ih _ (by rw [← d, ← he]; exact hdim) (X ⊔ R) (X ⊓ R)
      (B.map (LinearMap.mulLeft F a)) hsum hi hmul rfl
    rw [finrank_sup_add_finrank_inf_eq,he,mul_rank B ha] at step
    rw [← d]
    exact step

end MovingExceptions
