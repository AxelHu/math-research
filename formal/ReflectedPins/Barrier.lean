import ReflectedPins.Paths
import ReflectedPins.Explicit
import ReflectedPins.Saturation

/-! Finite lower bounds for the observable error, with a second version uniform over nearby exponents. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins



def Sample.weaken {n p : ℕ} {q s t E q' s' t' : ℝ} (P : Sample n p q s t E)
    (h₀ : 0 ≤ q') (hq : q' ≤ q) (hs : s' ≤ s) (ht : t' ≤ t) :
    Sample n p q' s' t' E where
  active := P.active
  rank := P.rank
  x := P.x
  α := P.α
  joint := P.joint
  size := P.size
  lower := h₀
  upper := hq.trans P.upper
  start := P.start
  stop := P.stop
  affine := P.affine
  zero_rank := P.zero_rank
  spatial_nn := P.spatial_nn
  incoming_nn := P.incoming_nn
  joint_nn := P.joint_nn
  joint_upper := P.joint_upper
  source := (mul_le_mul_of_nonneg_right (sub_le_sub hs (le_refl (1:ℝ)))
    (Nat.cast_nonneg _)).trans P.source
  pins := (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans P.pins
  prefix_bound := fun j hj =>
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (P.prefix_bound j hj)
  suffix_bound := fun j hj =>
    (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (Nat.cast_le.mpr hj))).trans
      (P.suffix_bound j hj)
  incoming_clip := P.incoming_clip
  variation := P.variation
  excess := P.excess
  budget := P.budget
  reflections := P.reflections

namespace Path

variable {p n r : ℕ} {s t q C δ : ℝ} (P : Path n p)

theorem finite_test (h₀ : 0 ≤ q) (h₁ : q ≤ p) (ht : (p:ℝ)/2 ≤ t)
    (g : Gain p q C r) (hr : C ≤ r) :
    critical (p+1) s t C*n ≤ thresholdCost n p q (5*P.error q s t) C r := by
  let T := P.sample s t h₀ h₁
  exact T.terminal.finite_threshold ht g (T.integral.gap hr)

/-- A nonasymptotic lower bound with explicit constants, for any
integer candidate with strict slack. -/
theorem barrier (h₀ : 0 ≤ q) (h₁ : q ≤ p) (ht : (p:ℝ)/2 ≤ t)
    (g : Gain p q C r) (hr : C ≤ r)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hs : testFactor p q C r*δ < critical (p+1) s t C) :
    δ^2*n < 5*P.error q s t := by
  by_contra! hw
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (P.positive.trans_le P.small)
  have hh := (P.finite_test (s:=s) h₀ h₁ ht g hr).trans
    ((P.sample s t h₀ h₁).rows.threshold_decay g hd hd' hw)
  exact hs.not_ge (le_of_mul_le_mul_right (by rw [mul_assoc];exact hh) hn)

/-- No sequence of finite paths can make all normalized errors small
at once, even after a fixed small reduction in the three exponents. -/
theorem uniform_barrier (hq : q = min s (min t (p:ℝ))) (hh : (p:ℝ)/2 < q)
    (ht : 0 < critical (p+1) s t (gamma p q)) :
    ∃ η : ℝ, 0 < η ∧ ∀ q' s' t' : ℝ, q-η ≤ q' → s-η ≤ s' → t-η ≤ t' →
      0 ≤ q' → q' ≤ p → ∀ (n : ℕ) (P : Path n p), η*n < P.error q' s' t' := by
  by_contra! h
  have hq' : q ≤ p := hq.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht' : q ≤ t := hq.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb : Nearby p q s t := by
    intro ε he
    refine ⟨max 0 (q-ε),s-ε,t-ε,le_max_right _ _,le_refl _,le_refl _,?_⟩
    intro δ hd
    obtain ⟨q',s',t',h₁,h₂,h₃,h₄,h₅,m,T,hT⟩ := h (min ε δ) (lt_min he hd)
    have hu := min_le_left ε δ
    have hv := min_le_right ε δ
    refine ⟨m,T.error q' s' t',hT.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)),?_⟩
    exact ⟨(T.sample s' t' h₄ h₅).weaken (le_max_left _ _)
      (max_le h₄ (by linarith only [hu,h₁])) (by linarith only [hu,h₂])
      (by linarith only [hu,h₃])⟩
  exact ht.not_ge (hb.threshold (hh.trans_le ht') hq' (by unfold rate;linarith only [hh]))

end Path

end ReflectedPins
