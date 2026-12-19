import MultiplicativeConvolutions.HaarStationaryEntropyRate

/-! Convert a uniform finite-depth price per completed block into a
true rate penalty, taking the separate marginal lower limits only
after making the bounds simultaneous over the finitely many arms. -/
noncomputable section
namespace MultiplicativeConvolutions.EntropyDepthBudget
open Filter Topology
open scoped Classical
variable {I : Type*} [Fintype I]

theorem rate_from_depth (f : I→ℝ→ℝ) (s : I→ℝ) (A : ℝ→ℝ) {q p C d : ℝ}
    (hq : 0<q) (hp : 0≤p)
    (hs : ∀ i u,u<s i→∀ᶠ t : ℝ in atTop,u<f i t/t)
    (hD : Tendsto (fun t : ℝ=>A t/t) atTop (𝓝 d))
    (h : ∀ t : ℝ,0<t→∑ i,f i t≤A t+(⌈t/q⌉₊:ℝ)*p+C) :
    (∑ i,s i)≤d+p/q := by
  have h₀ : Tendsto (fun t : ℝ=>(p+C)/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun t : ℝ=>A t/t+p/q+(p+C)/t) atTop (𝓝 (d+p/q)) := by
    simpa only [add_zero] using ((hD.add_const (p/q)).add h₀)
  by_contra! hn
  let e := ((∑ i,s i)-(d+p/q))/((Fintype.card I:ℝ)+1)
  have he : 0<e := div_pos (sub_pos.mpr hn) (by positivity)
  have hie : e*((Fintype.card I:ℝ)+1)=(∑ i,s i)-(d+p/q) := by
    unfold e;field_simp
  have hu : ∀ᶠ t : ℝ in atTop,∀ i,s i-e<f i t/t := eventually_all.mpr (fun i=>hs i _ (sub_lt_self _ he))
  have hc : ∑ i,(s i-e)≤d+p/q := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with t ht hpos
    have hk := (Nat.ceil_lt_add_one (div_nonneg hpos.le hq.le) : (⌈t/q⌉₊:ℝ)<t/q+1).le
    calc
      ∑ i,(s i-e) ≤ ∑ i,f i t/t := Finset.sum_le_sum (fun i _=>(ht i).le)
      _ = (∑ i,f i t)/t := (Finset.sum_div _ _ _).symm
      _ ≤ (A t+(t/q+1)*p+C)/t := div_le_div_of_nonneg_right
        ((h t hpos).trans (by linarith only [mul_le_mul_of_nonneg_right hk hp])) hpos.le
      _ = _ := by field_simp;ring
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hc
  nlinarith only [hc,hie,he]
end MultiplicativeConvolutions.EntropyDepthBudget
