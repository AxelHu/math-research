import PeakCoeff.Escape.Insertion

/-! Every maximizing odd return orbit satisfies all single-insertion
tests. A violated test produces a finite periodic improvement. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Filter Topology

def test (s r n : ℕ) (δ : ℝ) :=
  potential s r δ (gapMap s n (fixed s r)) - ((n:ℝ)-r)*pure s δ r

variable {s r n : ℕ} (hs : 3≤s) (hr : Odd r) (hn : Odd n)
include hs hr

theorem pin_limit (n : ℕ) : Tendsto (pin s r n) atTop (𝓝 (fixed s r)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (weight_pos hs r).le (weight_lt hs hr.pos)
  have v := (h.mul_const (gapMap s n (fixed s r)-fixed s r)).div
    ((h.mul_const (weight s n)).const_sub 1) (by norm_num : (1:ℝ)-0*weight s n≠0)
  simpa only [zero_mul,zero_div,add_zero] using v.const_add (fixed s r)

theorem insertion_limit (n : ℕ) (δ : ℝ) :
    Tendsto (fun k => insertion s r n δ (pin s r n k)) atTop (𝓝 (test s r n δ)) := by
  have he : insertion s r n δ (fixed s r)=test s r n δ := by
    rw [insertion,fixed_eq hs hr.pos,fixed_zero,sub_zero,test]
  have hc : Continuous (insertion s r n δ) := by
    have hv := potential_continuous hs hr.pos δ
    exact ((hv.comp (show Continuous (gapMap s n) by unfold gapMap; fun_prop)).sub
      (hv.comp (show Continuous (gapMap s r) by unfold gapMap; fun_prop))).sub continuous_const
  rw [←he]
  exact (hc.tendsto _).comp (pin_limit hs hr n)

include hn

theorem improvement {δ : ℝ} (ht : 0<test s r n δ) :
    ∀ᶠ k : ℕ in atTop, pure s δ r <
      pure s δ r + insertion s r n δ (pin s r n k)/(↑(n+k*r:ℕ):ℝ) ∧
      2*mean s δ+2*(pure s δ r + insertion s r n δ (pin s r n k)/(↑(n+k*r:ℕ):ℝ))
        ≤ average s (-angle s+δ) := by
  filter_upwards [(insertion_limit hs hr n δ).eventually_const_lt ht] with k hk
  have := hn.pos
  exact ⟨lt_add_of_pos_right _ (div_pos hk (by positivity)), changed_cycle hs hr hn δ k⟩

theorem necessary {δ : ℝ}
    (hopt : average s (-angle s+δ) = 2*mean s δ+2*pure s δ r) : test s r n δ≤0 := by
  by_contra! ht
  obtain ⟨k,hk,hk'⟩ := (improvement hs hr hn ht).exists
  linarith only [hopt,hk,hk']

end PeakEscape
