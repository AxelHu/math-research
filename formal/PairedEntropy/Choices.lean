import PairedEntropy.Budget

/-! The order of the constants, with all angular and spatial depths measured first in bits. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


open Filter

def bits (n : ℕ) := (n:ℝ)*log 2

theorem bits_pos {n : ℕ} (hn : 0 < n) : 0 < bits n :=
  mul_pos (by exact_mod_cast hn) (log_pos (by norm_num))

theorem bits_large {x : ℝ} (hx : 0 < x) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, R ≤ x*bits n := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (R/(x*log 2)))] with n hn
  unfold bits
  linarith only [(div_le_iff₀ (mul_pos hx hl)).mp hn]

def rounds (l k n : ℕ) := n/((l+4)*k)

def productCost (d b A : ℝ) := (d-1)*b+A
def spatialGain (l m : ℕ) (n b s η K : ℝ) := s*(((l:ℝ)+4)*(m*b))-(1+η)*n-K
def angularGain (m : ℕ) (b q η : ℝ) := (q-3*η)*(m*b)
def rootCost (m : ℕ) (b d K : ℝ) := d*(m*b)+K

structure Fixed (l k : ℕ) (d s q η A : ℝ) : Prop where
  positive : 0 < k
  eta : 0 < η
  dim : 1 ≤ d
  source_nonneg : 0 ≤ s
  source_top : s ≤ d
  direction_top : q ≤ d-1
  gap : d+13*η ≤ s+q
  blocks : d ≤ η*((l:ℝ)+4)
  polar : 2*log 2+A ≤ η*bits k
  light : d ≤ η*bits k

variable {l k : ℕ} {d s q η A : ℝ}

theorem choose_blocks (hd : 1 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ d) (hq : q ≤ d-1)
    (he : 0 < η) (hg : d+13*η ≤ s+q) :
    ∀ᶠ l : ℕ in atTop, ∀ A : ℝ, ∀ᶠ k : ℕ in atTop, Fixed l k d s q η A := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (d/η))] with l hl
  intro A
  filter_upwards [eventually_gt_atTop 0,bits_large he (2*log 2+A),bits_large he d] with k hk h₁ h₂
  exact ⟨hk, he,hd,hs,hs',hq,hg,by linarith only [(div_le_iff₀ he).mp hl,he],h₁,h₂⟩

theorem eventual_budget (F : Fixed l k d s q η A) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let m := rounds l k n
      let b := bits k
      Budget l m (bits n) b d s q η K (productCost d b A)
        (spatialGain l m (bits n) b s η K) (angularGain m b q η) (rootCost m b d K) K := by
  have hL : 0 < 2*((l:ℝ)+4) := by positivity
  filter_upwards [eventually_gt_atTop 0,bits_large zero_lt_one (2*((l:ℝ)+4)*bits k),
    bits_large F.eta (d*((l:ℝ)+4)*bits k + 2*K),
    bits_large F.eta (2*((l:ℝ)+4)*K)] with n hn h₁ h₂ h₃
  let m := rounds l k n
  let b := bits k
  have hw : Clock l m (bits n) b := clock_bits l n k F.positive
  have hu : ((l:ℝ)+4)*b ≤ bits n/2 := by unfold b;linarith only [h₁]
  have h₀ := zero_le_one.trans F.dim
  refine ⟨hw,bits_pos hn,F.eta,h₀,F.source_nonneg,F.source_top,F.direction_top,F.gap,
    F.blocks,?_,?_,hu,h₂,?_,le_rfl,le_rfl,le_rfl,le_rfl⟩
  · unfold productCost
    linarith only [F.polar]
  · exact (mul_le_of_le_one_right h₀ (exp_le_one_iff.mpr (neg_nonpos.mpr hw.step.le))).trans F.light
  · apply le_of_mul_le_mul_left _ hL
    have h₄ := mul_le_mul_of_nonneg_left (hw.twice hu) F.eta.le
    unfold b m at h₄
    linarith only [h₃,h₄]

end PairedEntropy
