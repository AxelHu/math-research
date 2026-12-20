import TangentChains.LiftedCone
import TangentChains.Separating

/-! The rotated second-order cone inequality is stable under addition.
Mixing the normalized ball coordinates with the two scale parameters
then proves convexity of the projected cone. -/

noncomputable section
namespace TangentChains.Marked

variable {n : ℕ}

theorem rotated_add {a b s t d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hs : s^2 ≤ a*d) (ht : t^2 ≤ b*e) :
    (s+t)^2 ≤ (a+b) * (d+e) := by
  have hp : (s*t)^2 ≤ (a*e)*(b*d) := by
    rw [mul_pow,show a*e*(b*d) = a*d*(b*e) by ring]
    exact mul_le_mul hs ht (sq_nonneg _) (mul_nonneg ha hd)
  have hu : 2*s*t ≤ a*e + b*d := by
    by_contra! hn
    have hv := add_nonneg (mul_nonneg ha he) (mul_nonneg hb hd)
    have hx := sq_lt_sq₀ hv (hv.trans (le_of_lt hn))
    linarith only [hx.mpr hn,hp,sq_nonneg (a*e - b*d)]
  linarith only [hs,ht,hu]

theorem lifted_add {k : Fin n} {p q : Space n} (hp : p ∈ lifted k)
    (hq : q ∈ lifted k) : p + q ∈ lifted k := by
  obtain ⟨x,hx,ha,hs,hd,hu,hy⟩ := hp
  obtain ⟨z,hz,hb,ht,he,hv,hw⟩ := hq
  let m := p.2.1 + q.2.1
  rcases (add_nonneg hs ht).eq_or_lt with h|h
  · have hp0 : p.2.1 = 0 := by linarith only [hs,ht,h]
    have hq0 : q.2.1 = 0 := by linarith only [hs,ht,h]
    rw [hp0,zero_smul] at hy
    rw [hq0,zero_smul] at hw
    change (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2) ∈ lifted k
    rw [← h,hy,hw,add_zero]
    exact axis_mem k (add_nonneg ha hb)
  let a := p.2.1/m
  let b := q.2.1/m
  have hm : 0 < m := h
  have h1 : 0 ≤ a := div_nonneg hs hm.le
  have h2 : 0 ≤ b := div_nonneg ht hm.le
  have h3 : a+b = 1 := by unfold a b; rw [← add_div,div_self hm.ne']
  have h4 : m*a = p.2.1 := mul_div_cancel₀ _ hm.ne'
  have h5 : m*b = q.2.1 := mul_div_cancel₀ _ hm.ne'
  refine ⟨_,rows_convex k hx hz h1 h2 h3,add_nonneg ha hb,hm.le,?_,?_,?_⟩
  · rw [defect_mix h3]
    exact add_nonneg (mul_nonneg h1 hd) (mul_nonneg h2 he)
  · change m ≤ (p.1+q.1) * defect (a • x + b • z)
    apply le_of_mul_le_mul_left _ hm
    rw [mul_left_comm m (p.1+q.1),defect_mix h3,mul_add m (a * defect x),← mul_assoc m a,
      ← mul_assoc m b,h4,h5,← pow_two]
    have hu' : p.2.1^2 ≤ p.1 * (p.2.1 * defect x) := by
      linarith only [mul_le_mul_of_nonneg_left hu hs]
    have hv' : q.2.1^2 ≤ q.1 * (q.2.1 * defect z) := by
      linarith only [mul_le_mul_of_nonneg_left hv ht]
    exact rotated_add ha hb (mul_nonneg hs hd) (mul_nonneg ht he) hu' hv'
  change p.2.2 + q.2.2 = m • position (a • x + b • z)
  rw [position_mix h3,smul_add,← mul_smul,← mul_smul,h4,h5,hy,hw]

theorem cone_hyp (k : Fin n) : ConeHyp (lifted k) where
  zero := axis_mem k le_rfl
  add := fun ⦃_ _⦄ hp hq => lifted_add hp hq
  scale := fun ⦃_ _⦄ hc hp => lifted_scale hc hp
  closed := lifted_closed k
  pointed := fun ⦃_⦄ hp hn => lifted_pointed hp hn

end TangentChains.Marked
