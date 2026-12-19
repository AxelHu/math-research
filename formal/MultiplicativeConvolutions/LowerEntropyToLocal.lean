import MultiplicativeConvolutions.NeighborGridMass
import MultiplicativeConvolutions.LocalToLowerEntropy
/-! The reverse entropy comparison: at every sufficiently fine real scale, most mass lies on cells whose neighbour mass is large. The remaining labels have a uniformly controlled entropy expense even if some individual cell probabilities are very small. -/
noncomputable section
namespace MultiplicativeConvolutions.LowerEntropyToLocal
open Set MeasureTheory Filter Topology Metric
open MultiplicativeConvolutions.NeighborGridMass MultiplicativeConvolutions.NeighborEntropyBudget
open MultiplicativeConvolutions.EntropyPopularEvents MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.EntropyGridGrowth
open MultiplicativeConvolutions.LocalToLowerEntropy MultiplicativeConvolutions.AveragedOriginalClockEntropy
open DiagonalDimension
open scoped Classical ENNReal
theorem count_cost (B : ℕ) {t : ℝ} (ht : 0≤t) :
    Real.log (Fintype.card (GridCoordinate (radius B t)))≤t+Real.log (4*(B:ℝ)+3):=by
  have hg:=log_grid_growth (Fin 1) B ht
  unfold logGridSize at hg
  have hc (k : ℕ) : Fintype.card (GridCoordinate k)=2*k+1:=by
    rw [Fintype.card_coe,Int.card_Icc]; omega
  simpa only [card_gridWord,Fintype.card_fin,pow_one,Nat.cast_one,one_mul,hc] using hg
theorem eventual_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) {d a : ℝ} (hd₀ : 0≤d)
    (hd : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 d)) (hda : d<a) :
    ∀ᶠ t : ℝ in atTop,integerEntropy μ t/t<a:=by
  by_contra! hhigh
  obtain ⟨v,hdv,hva⟩:=exists_between hda
  let L:=Real.log (4*(B:ℝ)+3)
  let K:=max 1 (max L (12/(a-v)))
  choose t ht hh using fun n : ℕ=>frequently_atTop.mp hhigh (max K ((n:ℝ)+1))
  have hK (n) : K≤t n:=(le_max_left _ _).trans (ht n)
  have hn (n : ℕ) : (n:ℝ)+1≤t n:=(le_max_right _ _).trans (ht n)
  have hT : Tendsto t atTop atTop:=tendsto_atTop_mono (fun n=>(by linarith only [hn n] : (n:ℝ)≤t n)) tendsto_natCast_atTop_atTop
  have hL (n) : L≤t n:=(le_max_left ..).trans ((le_max_right ..).trans (hK n))
  have hb (n) : 12≤(a-v)*t n:=by
    have hr : 12/(a-v)≤t n:=(le_max_right ..).trans ((le_max_right ..).trans (hK n))
    exact (by simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hva)).mp hr)
  have hpos (n) : 0<t n:=(zero_lt_one.trans_le ((le_max_left ..).trans (hK n)))
  let f (n : ℕ):=scalarGrid B (t n)
  let p (n : ℕ):=obsWeight μ (f n)
  let T (n : ℕ):=bad (nearMass (p n)) (v*t n)
  let S (n : ℕ):=(f n) ⁻¹' (T n:Set _)
  have hm (n) : Measurable (f n):=(measurable_of_countable (clipCoordinate _)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have hSm (n) : MeasurableSet (S n):=(hm n) (T n).measurableSet
  have hmass (n) : ENNReal.ofReal ((a-v)/4)≤μ (S n):=by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    change (a-v)/4≤μ.real ((f n) ⁻¹' (T n:Set _))
    rw [real_label_mass μ _ (hm n)]
    let N:ℝ:=Fintype.card (GridCoordinate (radius B (t n)))
    letI : Nonempty (GridCoordinate (radius B (t n))):=⟨f n 0⟩
    have hN : 0<N:=Nat.cast_pos.mpr Fintype.card_pos
    have hpn (i) : 0≤p n i:=ENNReal.toReal_nonneg
    have hm1 : ∑ i,p n i=1:=obsWeight_sum μ _ (hm n)
    have he:=entropy_budget (p n) (nearMass (p n)) hpn (fun i=>Finset.sum_nonneg (fun j _=>hpn j)) hm1 hN le_rfl (total _ hpn hm1)
      (mul_nonneg (hd₀.trans hdv.le) (hpos n).le)
    change marginalEntropy μ B (t n)≤v*t n+5+1+(∑ i∈T n,p n i)*Real.log N at he
    have hlog : Real.log N≤2*t n:=by
      have hc:=count_cost B (hpos n).le
      change Real.log N≤t n+L at hc
      linarith only [hc,hL n]
    have hhi:=hh n
    rw [true_marginal_grid μ B hB] at hhi
    have hlo:=(le_div_iff₀ (hpos n)).mp hhi
    by_contra! hn'
    change (∑ i∈T n,p n i)<(a-v)/4 at hn'
    have hmult : (∑ i∈T n,p n i)*Real.log N < ((a-v)/4)*(2*t n):=
      (mul_le_mul_of_nonneg_left hlog (Finset.sum_nonneg (fun i _=>hpn i))).trans_lt (mul_lt_mul_of_pos_right hn' (mul_pos (by norm_num) (hpos n)))
    nlinarith only [he,hlo,hmult,hb n]
  have hs : ∀ᵐ x ∂μ,∀ᶠ n in atTop,x∉S n:=(eventual_good μ B hB hdv hd).mono (fun x hx=>hT hx)
  exact (ENNReal.ofReal_pos.mpr (by linarith only [hva] : 0<(a-v)/4)).ne' (no_eventual_escape μ S hSm hmass hs)
theorem real_grid_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) {d : ℝ} (hd₀ : 0≤d)
    (hd : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun t : ℝ=>integerEntropy μ t/t) atTop (𝓝 d):=by
  apply tendsto_order.mpr
  refine ⟨fun a ha=>?_,fun b hb=>eventual_upper μ B hB hd₀ hd hb⟩
  have hlow:=dimension_eventual_bound μ B hB (ha.trans_le (local_le_lower μ B hB hd))
  exact hlow.mono (fun t ht=>by rwa [true_marginal_grid μ B hB t])
end MultiplicativeConvolutions.LowerEntropyToLocal
