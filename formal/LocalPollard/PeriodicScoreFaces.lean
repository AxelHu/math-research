import LocalPollard.PeriodicScoreClipped

/-! Reduction on all faces of the cube of the two input lengths and the test length. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

def leading (θ p q a : ℝ) : ℝ := gain θ p q a + gain θ q p a

def charge (p q a : ℝ) : ℝ := a * marginal a p q

def shortLeading (θ p q a : ℝ) : ℝ := leading θ p q a - θ * charge p q a

/-- A single change of variables for both leading terms. -/
def Represents (θ p q a z v w : ℝ) : Prop :=
  Feasible z v w ∧ leading θ p q a = pairScore θ z v w ∧
    charge p q a = z*(1+2*z-v-w)

variable {θ p q a z v w : ℝ}

theorem Represents.short (hr : Represents θ p q a z v w) :
    shortLeading θ p q a = adjustedScore θ z v w := by
  rw [shortLeading, hr.2.1, hr.2.2, adjustedScore]
  ring

theorem Represents.swap (hr : Represents θ p q a z v w) :
    Represents θ q p a z w v := by
  refine ⟨⟨hr.1.1,hr.1.2.2.1,hr.1.2.1,by linarith only [hr.1.2.2.2]⟩, ?_, ?_⟩
  · rw [leading, add_comm, ← leading, hr.2.1, pairScore, pairScore, add_comm]
  · have he : charge q p a = charge p q a := by
      unfold charge marginal
      rw [min_comm q p, add_comm q p, add_right_comm a q p]
    rw [he,hr.2.2]
    ring

private theorem gain_central (hθ : 0 ≤ θ) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hz : 0 ≤ z) (hzp : z ≤ p) (hzq : z ≤ q)
    (hza : z ≤ a) (hs : p+q+a-1 = 2*z) : gain θ p q a = wing θ z p := by
  have hu : p ≤ 1-|q-a| := by
    have h : |q-a| ≤ 1-p := abs_le.mpr
      ⟨by linarith only [hs,hzq], by linarith only [hs,hza]⟩
    linarith only [h]
  have hl : |q+a-1| ≤ p :=
    abs_le.mpr ⟨by linarith only [hs,hz], by linarith only [hs,hzp]⟩
  have h := gain_primitive hθ (hz.trans hzp) hq ha
  rw [min_eq_left hu, min_eq_right hl, show q+a-1 = -(p-2*z) by linarith only [hs],
    abs_neg] at h
  linarith only [h, wing_primitive hθ z p]

theorem represents_central (hθ : 0 ≤ θ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hzp : z ≤ p) (hzq : z ≤ q) (hza : z ≤ a)
    (hs : p+q+a-1 = 2*z) : Represents θ p q a z p q := by
  refine ⟨⟨hz,hzp,hzq,by linarith only [hs,hza]⟩, ?_, ?_⟩
  · rw [leading, pairScore, gain_central hθ hq ha hz hzp hzq hza hs,
      gain_central hθ hp ha hz hzq hzp hza (by linarith only [hs])]
  · have hl : max (p+q-1) 0 ≤ z := max_le (by linarith only [hs,hza]) hz
    rw [charge, marginal, show (a+p+q-1)/2 = z by linarith only [hs],
      min_eq_right (le_min hzp hzq), max_eq_right hl]
    linarith only [congrArg (fun u : ℝ => u*z) hs]

private theorem gain_zero (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (h : p ≤ |q+a-1|) : gain θ p q a = 0 := by
  have hu : p ≤ 1-|q-a| := by
    rcases le_total 0 (q+a-1) with ht|ht
    · rw [abs_of_nonneg ht] at h
      have hu : |q-a| ≤ 1-p := abs_le.mpr
        ⟨by linarith only [h,ha.2], by linarith only [h,hq.2]⟩
      linarith only [hu]
    · rw [abs_of_nonpos ht] at h
      have hu : |q-a| ≤ 1-p := abs_le.mpr
        ⟨by linarith only [h,hq.1], by linarith only [h,ha.1]⟩
      linarith only [hu]
  have he := gain_primitive hθ hp hq ha
  rw [min_eq_left hu,min_eq_left h] at he
  linarith only [he]

private theorem gain_cut (hθ : 0 ≤ θ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (h : a ≤ p+q-1) : gain θ p q a = wing θ a (1+a-q) := by
  have hu : 1-|q-a| ≤ p := by
    rw [abs_of_nonneg (by linarith only [h,hp.2] : 0 ≤ q-a)]
    linarith only [h]
  have hl : |q+a-1| ≤ p := abs_le.mpr
    ⟨by linarith only [h,ha.1], by linarith only [h,hq.2]⟩
  have he := gain_primitive hθ hp.1 hq ha
  rw [min_eq_right hu, min_eq_right hl,
    abs_of_nonneg (by linarith only [h,hp.2] : 0 ≤ q-a),
    show 1-(q-a) = 1+a-q by ring, show q+a-1 = -(1+a-q-2*a) by ring, abs_neg] at he
  linarith only [he, wing_primitive hθ a (1+a-q)]

private theorem gain_swap (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) : gain θ p q a = gain θ p a q := by
  have he := gain_primitive hθ hp hq ha
  rw [abs_sub_comm q a, add_comm q a] at he
  linarith only [he, gain_primitive hθ hp ha hq]

theorem represents_empty (hθ : 0 ≤ θ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hs : p+q+a ≤ 1) : Represents θ p q a 0 0 0 := by
  refine ⟨⟨le_rfl,le_rfl,le_rfl,by norm_num⟩, ?_, ?_⟩
  · have h₁ : p ≤ |q+a-1| := le_trans (by linarith only [hs]) (neg_le_abs _)
    have h₂ : q ≤ |p+a-1| := le_trans (by linarith only [hs]) (neg_le_abs _)
    have hw := wing_primitive hθ 0 0
    rw [mul_zero,sub_zero,abs_zero] at hw
    rw [leading,pairScore,gain_zero hθ hp.1 hq ha h₁,gain_zero hθ hq.1 hp ha h₂]
    linarith only [hw]
  · rw [charge, marginal, max_eq_right (by linarith only [hs,ha.1] : p+q-1 ≤ 0),
      max_eq_left (min_le_of_right_le (by linarith only [hs] : (a+p+q-1)/2 ≤ 0))]
    ring

theorem represents_test (hθ : 0 ≤ θ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hs : a ≤ p+q-1) : Represents θ p q a a (1+a-q) (1+a-p) := by
  refine ⟨⟨ha.1,by linarith only [hq.2],by linarith only [hp.2],
    by linarith only [hs]⟩, ?_, ?_⟩
  · rw [leading,pairScore,gain_cut hθ hp hq ha hs,
      gain_cut hθ hq hp ha (by linarith only [hs])]
  · rw [charge,marginal,max_eq_left (ha.1.trans hs),
      max_eq_left (min_le_of_right_le (by linarith only [hs] : (a+p+q-1)/2 ≤ p+q-1))]
    ring

theorem represents_left (hθ : 0 ≤ θ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hs : p ≤ q+a-1) : Represents θ p q a p p (1+p-a) := by
  refine ⟨⟨hp.1,le_rfl,by linarith only [ha.2], by linarith only [hs,hq.2]⟩, ?_, ?_⟩
  · have hw := wing_primitive hθ p p
    rw [show p-2*p = -p by ring, abs_neg, abs_of_nonneg hp.1] at hw
    rw [leading,pairScore,gain_zero hθ hp.1 hq ha (hs.trans (le_abs_self _)),
      gain_swap hθ hq.1 hp ha, gain_cut hθ hq ha hp hs]
    linarith only [hw]
  · rw [charge,marginal,min_eq_left (by linarith only [hs,ha.2] : p ≤ q),
      min_eq_left (by linarith only [hs] : p ≤ (a+p+q-1)/2),
      max_eq_right (max_le (by linarith only [hq.2] : p+q-1 ≤ p) hp.1)]
    ring

theorem represent (hθ : 0 ≤ θ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ z v w, Represents θ p q a z v w := by
  rcases le_total (p+q+a) 1 with h|h
  · exact ⟨_,_,_,represents_empty hθ hp hq ha h⟩
  rcases le_total a (p+q-1) with h₁|h₁
  · exact ⟨_,_,_,represents_test hθ hp hq ha h₁⟩
  rcases le_total p (q+a-1) with h₂|h₂
  · exact ⟨_,_,_,represents_left hθ hp hq ha h₂⟩
  rcases le_total q (p+a-1) with h₃|h₃
  · exact ⟨_,_,_,(represents_left hθ hq hp ha h₃).swap⟩
  refine ⟨(p+q+a-1)/2,p,q,represents_central hθ hp hq ha ?_ ?_ ?_ ?_ ?_⟩ <;>
    linarith only [h,h₁,h₂,h₃]

end LocalPollard.PeriodicScore
