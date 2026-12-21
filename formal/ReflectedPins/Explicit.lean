import ReflectedPins.Nearby

/-! The explicit equal-dimension corollary, including input exponents above p. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def cutoff (p : ℝ) := (p+1)/(3*p+√(9*p^2+2*(p+1)*(4*p+2)))

theorem range_cutoff {p : ℝ} (hp : 2 ≤ p) :
    0 < cutoff p ∧ cutoff p < 1/2 := by
  have hp' : 0 < p := by linarith only [hp]
  have hv : 0 < √(9*p^2+2*(p+1)*(4*p+2)) := by positivity
  unfold cutoff
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith only [hv,hp])⟩

theorem above_cutoff {p a : ℝ} (hp : 2 ≤ p) (ha : cutoff p < a) :
    0 < (4*p+2)*a^2 + 3*p*a - (p+1)/2 := by
  let L := √(9*p^2+2*(p+1)*(4*p+2))
  have hp' : 0 < p := by linarith only [hp]
  have ha' := (range_cutoff hp).1.trans ha
  have hL : 0 < L := by unfold L;positivity
  have hsq : L^2 = 9*p^2+2*(p+1)*(4*p+2) := Real.sq_sqrt (by positivity)
  have h₁ : p+1 < a*(3*p+L) := (div_lt_iff₀ (by positivity : 0 < 3*p+L)).mp ha
  have h₂ : 0 < (2*(4*p+2)*a+3*p-L)*(3*p+L) := by
    linarith only [hsq,mul_lt_mul_of_pos_left h₁ (show 0 < 2*(4*p+2) by positivity)]
  have h₃ := pos_of_mul_pos_left h₂ (show 0 ≤ 3*p+L by positivity)
  have h₄ := mul_pos h₃ (show 0 < 2*(4*p+2)*a+3*p+L by positivity)
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*(4*p+2) by positivity)
  linarith only [h₄,hsq]

theorem critical_equal {p : ℕ} {a q : ℝ} (hp : 2 ≤ (p:ℝ))
    (ha : cutoff p < a) (hq : q = ((p:ℝ)+1)/2+a) (hq' : q ≤ p) :
    0 < critical (p+1) q q (gamma p q) := by
  have ha' := (range_cutoff hp).1.trans ha
  have hqpos : 0 < q := by linarith only [ha',hp,hq]
  have hr : 0 < rate p q := by unfold rate;linarith only [hq,ha']
  have hg := (div_le_iff₀ hqpos).mp (gamma_bound hq' hr)
  have hh := mul_le_mul_of_nonneg_right hg (show 0 ≤ q+q-(p+1) by linarith only [hq,ha'])
  apply pos_of_mul_pos_right _ hqpos.le
  unfold rate at hh
  unfold critical
  rw [hq] at hh ⊢
  linarith only [hh,above_cutoff hp ha]

theorem Nearby.explicit {p : ℕ} {s t q : ℝ} (hp : 2 ≤ p)
    (hs : ((p:ℝ)+1)/2+cutoff p < s) (ht : ((p:ℝ)+1)/2+cutoff p < t)
    (hq : q = min s (min t (p:ℝ))) : ¬ Nearby p q s t := by
  intro P
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hl : ((p:ℝ)+1)/2+cutoff p < q := by
    rw [hq]
    exact lt_min hs (lt_min ht (by linarith only [hp',(range_cutoff hp').2]))
  have hb : (p:ℝ)/2 < q := by linarith only [hl,(range_cutoff hp').1]
  have hq' : q ≤ p := hq.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have P' : Nearby p q q q := by
    intro ε he
    obtain ⟨q',s',t',hu,hv,hw,R⟩ := P ε he
    have h₁ : q ≤ s := hq.le.trans (min_le_left _ _)
    have h₂ : q ≤ t := hq.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨q',s',t',hu,by linarith only [h₁,hv],by linarith only [h₂,hw],R⟩
  have hh := critical_equal hp' (show cutoff p < q-((p:ℝ)+1)/2 by linarith only [hl])
    (by ring : q = ((p:ℝ)+1)/2+(q-((p:ℝ)+1)/2)) hq'
  exact hh.not_ge (P'.threshold hb hq' (by unfold rate;linarith only [hb]))

end ReflectedPins
