import BarrierPhase.Lower

/-!
# A width-independent lower constant
-/

namespace BarrierPhase.Family

open Real Filter

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

private theorem choose_b {B a : ℝ} (ha : a < 0) : ∃ b : ℝ,
    0 < b ∧ b ≤ 1 ∧ b*exp (B/2) ≤ 1 ∧ 2*b ≤ -a := by
  let b := min 1 (min (-a/2) (exp (B/2))⁻¹)
  have h : b ≤ -a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h' : b ≤ (exp (B/2))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hn := neg_pos.mpr ha
  refine ⟨b,by unfold b; positivity,min_le_left _ _,?_,by linarith⟩
  simpa only [inv_mul_cancel₀ (exp_pos _).ne'] using
    (mul_le_mul_of_nonneg_right h' (exp_pos (B/2)).le)

private theorem choose_c {B b : ℝ} (hb : 0 < b) : ∃ c : ℝ,
    0 < c ∧ c*32 ≤ 1 ∧
      (Fintype.card ι:ℝ)*c*(1024*exp (B/2)) ≤ b*(F.step.M-1) := by
  let K := (Fintype.card ι:ℝ)*(1024*exp (B/2))
  have hp : 0 < b*(F.step.M-1) := mul_pos hb (sub_pos.mpr F.step.exp_gap)
  have hk : 0 ≤ K := by unfold K; positivity
  let c := min (1/32) (b*(F.step.M-1)/(K+1))
  have hc : 0 < c := by unfold c; positivity
  have h : c ≤ 1/32 := min_le_left _ _
  have h' := (le_div_iff₀ (show 0 < K+1 by positivity)).mp
    (show c ≤ b*(F.step.M-1)/(K+1) from min_le_right _ _)
  refine ⟨c,hc,by linarith,?_⟩
  unfold K at h'
  linarith only [h',hc]

theorem eventual_lower :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ W in atTop,
      k*exp (-W) ≤ F.survival (drift F.step.C W) 0 := by
  obtain ⟨u,i,hu,ha,hd⟩ := F.atom
  obtain ⟨B,hB,hbound⟩ := F.step.bounded
  obtain ⟨b,hb,hb₁,hb₂,hb₃⟩ := choose_b (B := B) hd
  obtain ⟨c,hc,hc₁,hc₂⟩ := F.choose_c (B := B) hb
  obtain ⟨J,L,hJ,hL,hm⟩ := F.step.margins
  refine ⟨F.P.p u*c*b*exp (-L),by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (4*B)] with W H hW
  have hh := H.signs 1 (by simp)
  simp only [one_mul] at hh
  obtain ⟨_,hJ',hstep⟩ := hh
  have hw : 0 < W+L := by linarith
  have h : F.step.Lower (W+L) J b B (Fintype.card ι*c) (drift F.step.C W) := by
    refine ⟨hw,by rwa [abs_of_pos hJ],by linarith,hbound,
      div_nonneg F.step.C_pos.le (sq_nonneg _),H.slow,hb.le,hb₁,hb₂,
      by positivity,hc₂,?_⟩
    intro x hx hx'
    have hg := hstep x (interval_nonneg hw hx hx')
    unfold profile
    linarith only [hg,sq_nonneg ((W+L)⁻¹)]
  apply le_trans _ (F.lower_at_zero h hc hc₁ ha hb₃)
  rw [neg_add,exp_add]
  exact le_of_eq (by ring)

end

end BarrierPhase.Family
