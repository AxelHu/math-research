import OneStatePair.PairFrequency
import OneStatePair.PairWindows
import Mathlib.Dynamics.Ergodic.Function

/-!
# A common period and the limiting probability of each residue class
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

/-- The graph of a shift need not be absolutely continuous with
respect to the product. The countability of the states allows us to
pull back this particular invariance identity anyway. -/
theorem invariant_on_paths {K : ℕ → ℕ → ℝ}
    (inv : ∀ᵐ z ∂p.μ.prod p.μ, tagged p K (both 1 z) = tagged p K z) :
    ∃ r : ℕ → ℝ, ∀ n : ℕ, ∀ᵐ x ∂p.μ, tagged p K (x,shift n x) = r n := by
  have full : ∀ᵐ y ∂p.μ, ∀ i j : ℕ,
      (∀ᵐ z ∂p.μ, K j (p.state (shift 1 z)) = K i (p.state z)) →
        K j (p.state (shift 1 y)) = K i (p.state y) := by
    refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
    by_cases h : ∀ᵐ z ∂p.μ, K j (p.state (shift 1 z)) = K i (p.state z)
    · exact h.mono fun _ a _ => a
    exact Eventually.of_forall fun _ a => (h a).elim
  have one (n : ℕ) : ∃ c, ∀ᵐ x ∂p.μ, tagged p K (x,shift n x) = c := by
    let g := fun x : Path A => tagged p K (x,shift n x)
    have mg : Measurable g := (tagged_meas p K).comp (measurable_id.prodMk (measurable_shift _))
    apply p.erg.ae_eq_const_of_ae_eq_comp₀ mg.nullMeasurable
    filter_upwards [Measure.ae_ae_of_ae_prod inv,
      (p.moves n).quasiMeasurePreserving.ae full] with x hx hy
    have e := hy (p.state x) (p.state (shift 1 x)) hx
    change K (p.state (shift 1 x)) (p.state ((shift n ∘ shift 1) x)) = _
    rw [←shift_add,add_comm (1:ℤ),shift_add]
    exact e
  exact Classical.axiomOfChoice one

def mass (p : Law A) (s t n : ℕ) := p.μ.real (edge p s t n)

theorem hit_value {K : ℕ → ℕ → ℝ} {r : ℕ → ℝ}
    (law : ∀ n : ℕ, ∀ᵐ x ∂p.μ, tagged p K (x,shift n x) = r n)
    {n : ℕ} (live : 0 < mass p s t n) : r n = K s t := by
  obtain ⟨x,hx,h⟩ := p.witness (ENNReal.toReal_pos_iff.mp live).1.ne' (law n)
  exact h.symm.trans (congrArg₂ K hx.1 hx.2)

/-- Every positive return time of any single state is a period of
the limiting sequence. -/
theorem return_period {K : ℕ → ℕ → ℝ} {r : ℕ → ℝ}
    (law : ∀ n : ℕ, ∀ᵐ x ∂p.μ, tagged p K (x,shift n x) = r n)
    {i d : ℕ} (live : 0 < mass p i i d) (n : ℕ) : r (n+d) = r n := by
  obtain ⟨x,hx,a,b⟩ := p.witness (ENNReal.toReal_pos_iff.mp live).1.ne'
    ((law (n+d)).and ((p.moves d).quasiMeasurePreserving.ae (law n)))
  apply a.symm.trans
  change K (p.state x) (p.state (shift (↑(n+d)) x)) = _
  rw [hx.1,←hx.2,Nat.cast_add,add_comm (n:ℤ),shift_add]
  exact b

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

/-! The normalization of a one-residue limiting profile is forced by
the ergodic mean of the endpoint masses. Neither state needs to be active. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A}

/-- The average of the endpoint masses tends to the product of the
marginals, starting from any fixed cutoff. Integrating the mean error
on the first cell avoids dividing by its probability. -/
theorem mass_cesaro (p : Law A) (s t N : ℕ) :
    Tendsto (fun L : ℕ => (∑ i ∈ Finset.range L, mass p s t (i+N)) / (L:ℝ))
      atTop (𝓝 (share p s t)) := by
  let hit (n : ℕ) := shift (A := A) n ⁻¹' p.cell t
  have mh (n : ℕ) : MeasurableSet (hit n) := (p.moves n).measurable (p.cell_m t)
  let f := (hit N).indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator (mh N)
  have it : Integrable f p.μ := (integrable_const _).indicator (mh N)
  have nn : ∀ x, 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one)
  have val : (∫ x, f x ∂p.μ) = p.μ.real (p.cell t) := by
    rw [integral_indicator_const _ (mh N), smul_eq_mul, mul_one]
    exact congrArg ENNReal.toReal ((p.moves N).measure_preimage (p.cell_m t).nullMeasurableSet)
  have lim := Average.mean p.erg mf it nn
  rw [val] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) lim
  have ip (i : ℕ) : Integrable (fun x => f (shift i x)) (p.μ.restrict (p.cell s)) :=
    ((p.moves i).integrable_comp_of_integrable it).restrict
  have term (i : ℕ) : (∫ x in p.cell s, f (shift i x) ∂p.μ) = mass p s t (i+N) := by
    have shifted : (fun x => f (shift i x)) = (hit (i+N)).indicator (fun _ => (1:ℝ)) := by
      funext x
      simp only [f, hit, Nat.cast_add, shift_add, Set.indicator, mem_preimage, Function.comp_apply]
    rw [shifted, setIntegral_indicator (mh _), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have ia := Average.int_avg p.erg.toMeasurePreserving it L
  have e : (∑ i ∈ Finset.range L, mass p s t (i+N)) / (L:ℝ) - share p s t =
      ∫ x in p.cell s, Average.avg (shift 1) f L x - p.μ.real (p.cell t) ∂p.μ := by
    rw [integral_sub ia.restrict (integrable_const _), setIntegral_const, smul_eq_mul]
    simp only [Average.avg, Drift.path_total, integral_div]
    rw [integral_finset_sum _ (fun i _ => ip i)]
    simp only [term, share]
  rw [e, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral ((ia.sub (integrable_const _)).abs)
      (Eventually.of_forall fun _ => abs_nonneg _))

private theorem full_periods {a d : ℕ} (ha : a < d) (c : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (N*d), if i % d = a then c else 0) = (N:ℝ) * c := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have block : (∑ i ∈ Finset.range d, if (N*d+i) % d = a then c else 0) = c := by
      calc
        _ = ∑ i ∈ Finset.range d, if i = a then c else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
        _ = c := by rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr ha)]
    rw [block, Nat.cast_succ, add_mul, one_mul]

/-- There is exactly one distinguished residue in each period. -/
theorem cycle_mean {s t : ℕ} {d a : ℕ} (hd : 0 < d) (ha : a < d) {c : ℝ}
    (lim : Tendsto (fun n => mass p s t n - if n % d = a then c else 0) atTop (𝓝 0)) :
    c = (d:ℝ) * share p s t := by
  have mean := mass_cesaro p s t 0
  have period : Tendsto (fun N : ℕ => N*d) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_right N hd) tendsto_id
  have profile : Tendsto (fun _ : ℕ => c / (d:ℝ)) atTop (𝓝 (share p s t)) := by
    have diff := (mean.sub lim.cesaro).comp period
    rw [sub_zero] at diff
    apply diff.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    simp only [Function.comp_apply, Nat.add_zero, Finset.sum_sub_distrib, full_periods ha,
      Nat.cast_mul]
    field_simp
    ring
  have eq : c / (d:ℝ) = share p s t := tendsto_nhds_unique tendsto_const_nhds profile
  exact ((div_eq_iff (by positivity : (d:ℝ) ≠ 0)).mp eq).trans (mul_comm _ _)

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

/-! A fixed pair of active states has arbitrarily late occurrences of
substantial probability. No mixing assumption is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A}

/-- Start the ergodic average at the prescribed lower cutoff. Its integral
on the first state tends to the product of the two state probabilities. -/
theorem large_event {s t : ℕ} (hs : s ∈ p.active) (ht : t ∈ p.active) (N : ℕ) :
    ∃ n ≥ N, share p s t / 2 < p.μ.real (edge p s t n) := by
  have ps : 0 < p.μ.real (p.cell s) := ENNReal.toReal_pos hs (measure_ne_top _ _)
  have pt : 0 < p.μ.real (p.cell t) := ENNReal.toReal_pos ht (measure_ne_top _ _)
  have pos : 0 < share p s t := mul_pos ps pt
  obtain ⟨L,h⟩ := ((mass_cesaro p s t N).eventually (lt_mem_nhds (half_lt_self pos))).exists
  by_contra! small
  have total := Finset.sum_le_sum (s := Finset.range L)
    (fun i _ => show mass p s t (i+N) ≤ share p s t / 2 from small _ (Nat.le_add_left _ _))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at total
  rcases L.eq_zero_or_pos with z|l
  · subst L
    simp only [Nat.cast_zero,div_zero] at h
    exact (half_pos pos).not_gt h
  have low := (lt_div_iff₀ (Nat.cast_pos.mpr l)).mp h
  linarith only [low,total]

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

/-!
# A common period for active states

Two lengths with the same endpoints yield two genuine return times on
one trajectory. Their difference is the length difference. This avoids
any assumption that positive transitions can be freely concatenated.
-/

noncomputable section
open MeasureTheory Set Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A}

private def universal (p : Law A) (d : ℕ) : Prop :=
  ∀ r : ℕ → ℝ, (∀ i e : ℕ, 0 < mass p i i e → ∀ n, r (n+e) = r n) →
    ∀ n, r (n+d) = r n

private theorem difference_period {s t n m : ℕ}
    (le : n ≤ m) (a : 0 < mass p s t n) (b : 0 < mass p s t m) :
    universal p (m-n) := by
  have typical (i : ℕ) : ∀ᵐ x ∂p.μ, ∀ l : ℕ, x ∈ edge p i i l → 0 < mass p i i l :=
    ae_all_iff.mpr fun l => (p.occurs (edge p i i l)).mono
      (fun _ h z => ENNReal.toReal_pos (h z) (measure_ne_top _ _))
  have visit := p.visit (edge_m p s t m) (ENNReal.toReal_pos_iff.mp b).1.ne'
  obtain ⟨x,hx,⟨k,hk⟩,start,finish⟩ :=
    p.witness (ENNReal.toReal_pos_iff.mp a).1.ne'
      (visit.and ((typical s).and ((p.moves n).quasiMeasurePreserving.ae (typical t))))
  have first : 0 < mass p s s k := start k ⟨hx.1,hk.1⟩
  have last : 0 < mass p t t (k+(m-n)) := by
    refine finish _ ⟨hx.2,?_⟩
    have eq : shift (↑(k+(m-n)) : ℤ) ∘ (shift n : Path A → Path A) = shift m ∘ shift k := by
      rw [← shift_add,← shift_add]
      congr 1
      omega
    change p.state ((shift (↑(k+(m-n)) : ℤ) ∘ shift n) x) = t
    rw [eq]
    exact hk.2
  intro r returns j
  have h := returns t _ last j
  rw [add_comm k (m-n),← add_assoc,returns s k first] at h
  exact h

private theorem remainder_period {d e : ℕ} (hd : universal p d) (he : universal p e) :
    universal p (e % d) := by
  intro r h n
  have multiple (j q : ℕ) : r (j+d*q) = r j := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← add_assoc,hd r h,ih]
  have step := he r h n
  rw [← Nat.mod_add_div e d,← add_assoc,multiple] at step
  exact step

/-- The least positive common period of the sequences respecting all
state returns determines a single residue class for each endpoint pair. -/
theorem common_period (p : Law A) : ∃ d : ℕ, 0 < d ∧
    (∀ r : ℕ → ℝ, (∀ i e : ℕ, 0 < mass p i i e → ∀ n, r (n+e) = r n) →
      ∀ n, r (n+d) = r n) ∧
    ∀ s t n m : ℕ, 0 < mass p s t n → 0 < mass p s t m → n % d = m % d := by
  have existsPeriod : ∃ d : ℕ, 0 < d ∧ universal p d := by
    obtain ⟨x,h⟩ := p.active_ae.exists
    obtain ⟨d,pos,large⟩ := large_event h h 1
    have nn : 0 ≤ share p (p.state x) (p.state x) :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    exact ⟨d,pos,fun r hr => hr (p.state x) d ((div_nonneg nn (by norm_num : (0:ℝ) ≤ 2)).trans_lt large)⟩
  let d := Nat.find existsPeriod
  obtain ⟨pos,h⟩ := Nat.find_spec existsPeriod
  have divides (e : ℕ) (he : universal p e) : d ∣ e := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra ne
    exact (Nat.mod_lt e pos).not_ge (Nat.find_min' existsPeriod
      ⟨Nat.pos_of_ne_zero ne,remainder_period h he⟩)
  refine ⟨d,pos,h,?_⟩
  intro s t n m a b
  rcases le_total n m with le|le
  · exact (Nat.modEq_iff_dvd' le).mpr (divides _ (difference_period le a b))
  exact ((Nat.modEq_iff_dvd' le).mpr (divides _ (difference_period le b a))).symm

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

/-- The constants on the shifted graphs form a periodic sequence, and
one of its entries controls every length of positive mass for this row. -/
structure Profile (p : Law A) (s t : ℕ) where
  K : ℕ → ℕ → ℝ
  r : ℕ → ℝ
  graph : ∀ n : ℕ, ∀ᵐ x ∂p.μ, tagged p K (x,shift n x) = r n
  control : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ n : ℕ, L ≤ n →
    |mass p s t n - r n| < ε ∧
    (∫ x, |rowFreq p s t n L x - mass p s t n| ∂p.μ) < ε

theorem profile (p : Law A) (s t : ℕ) : Nonempty (Profile p s t) := by
  obtain ⟨F,m,inv,fwd,back⟩ := product_mean p s t
  obtain ⟨K,eq⟩ := factor_mean p s t F m fwd back
  have move : MeasurePreserving (both 1) (p.μ.prod p.μ) (p.μ.prod p.μ) :=
    p.erg.toMeasurePreserving.prod p.erg.toMeasurePreserving
  have valid : ∀ᵐ z ∂p.μ.prod p.μ, tagged p K (both 1 z) = tagged p K z := by
    filter_upwards [eq,move.quasiMeasurePreserving.ae eq,inv] with z e h g
    exact h.symm.trans (g.trans e)
  obtain ⟨r,graph⟩ := invariant_on_paths valid
  refine ⟨K,r,graph,?_⟩
  intro ε pos
  obtain ⟨δ,d,cap⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1)
    (show 0 < ε/6 by positivity))
  have transfer := transfer_mean p s t K (fwd.congr (fun _ => .rfl) eq) δ d
  filter_upwards [transfer,eventually_gt_atTop (0:ℕ)] with L h l
  intro n hn
  have price : p.μ.real {x | δ ≤ |rowFreq p s t n L x - r n|} < δ := by
    refine lt_of_eq_of_lt (measureReal_congr ?_) (h n hn)
    filter_upwards [graph n] with x hx
    change (δ ≤ |rowFreq p s t n L x - r n|) =
      (δ ≤ |rowFreq p s t n L x - tagged p K (x,shift n x)|)
    rw [hx]
  obtain ⟨a,b⟩ := freq_price p s t n l d (lt_min_iff.mp cap).1 price
  unfold mass
  have small := (lt_min_iff.mp cap).2
  constructor <;> linarith only [a,b,small,d]

theorem Profile.converges (P : Profile p s t) :
    Tendsto (fun n => mass p s t n - P.r n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨L,h⟩ := (P.control ε pos).exists
  filter_upwards [eventually_ge_atTop L] with n hn
  simpa only [Real.dist_eq,sub_zero] using (h n hn).1

theorem aligned (p : Law A) (s t : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ L in atTop, ∀ n : ℕ,
      (∫ x, |count (fun u : ℕ × ℕ => window p s t n L (u.1,u.1)) L x -
        mass p s t (n+L)| ∂p.μ) < ε := by
  obtain ⟨P⟩ := profile p s t
  filter_upwards [P.control ε pos,eventually_gt_atTop (0:ℕ)] with L h l
  intro n
  simp only [freq_eq p s t n l]
  exact (h (n+L) (Nat.le_add_left _ _)).2

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

private theorem reduce_period {r : ℕ → ℝ} {d : ℕ} (h : ∀ n, r (n+d) = r n)
    (n : ℕ) : r n = r (n % d) := by
  have step (b k : ℕ) : r (b + d*k) = r b := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  simpa only [Nat.mod_add_div] using step (n % d) (n/d)

def ResidueLaw (p : Law A) (s t d a : ℕ) :=
  a < d ∧
  (∀ m, 0 < mass p s t m → m % d = a) ∧
  (∀ᶠ m in atTop, 0 < mass p s t m ↔ m % d = a) ∧
  Tendsto (fun m => mass p s t m - if m % d = a then (d:ℝ) * share p s t else 0)
    atTop (𝓝 0)

/-- One period for every pair, with no Markov or mixing assumption.
Forbidden lengths outside the class have zero mass even before the limit. -/
theorem cyclic (p : Law A) :
    ∃ d : ℕ, 0 < d ∧ ∀ s ∈ p.active, ∀ t ∈ p.active, ∃ a, ResidueLaw p s t d a := by
  obtain ⟨d,hd,period,same⟩ := common_period p
  refine ⟨d,hd,?_⟩
  intro i hi j hj
  obtain ⟨P⟩ := profile p i j
  obtain ⟨m,_,high⟩ := large_event hi hj 0
  have hm : 0 < mass p i j m := (half_pos (share_pos hi hj)).trans high
  let a := m % d
  have ha : a < d := Nat.mod_lt m hd
  have only : ∀ n, 0 < mass p i j n → n % d = a := fun n h => same i j n m h hm
  have per := period P.r fun _ _ live => return_period P.graph live
  have const : ∀ n, n % d = a → P.r n = P.r m := by
    intro n eq
    exact (reduce_period per n).trans ((congrArg P.r eq).trans (reduce_period per m).symm)
  have limit : Tendsto (fun n => mass p i j n - if n % d = a then P.r m else 0)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [Metric.tendsto_nhds.mp P.converges ε pos] with n h
    by_cases e : n % d = a
    · rw [if_pos e,←const n e]
      exact h
    have z : mass p i j n = 0 :=
      le_antisymm (le_of_not_gt fun h => e (only n h)) measureReal_nonneg
    simpa only [if_neg e,z,sub_zero,dist_self] using pos
  have val := cycle_mean hd ha limit
  rw [val] at limit
  refine ⟨a,ha,only,?_,limit⟩
  have good := mul_pos (Nat.cast_pos.mpr hd) (share_pos hi hj)
  filter_upwards [limit.eventually (lt_mem_nhds (neg_neg_of_pos good))] with n h
  refine ⟨only n,fun he => ?_⟩
  rw [if_pos he] at h
  linarith only [h]

/-- The lower bound is uniform over sufficiently long admissible lengths. -/
theorem positive_rows (hs : s ∈ p.active) (ht : t ∈ p.active) :
    ∀ᶠ n in atTop, 0 < mass p s t n → share p s t / 2 ≤ mass p s t n := by
  obtain ⟨d,hd,law⟩ := cyclic p
  obtain ⟨a,_,only,_,lim⟩ := law s hs t ht
  have pos := share_pos hs ht
  have le : share p s t ≤ d * share p s t :=
    le_mul_of_one_le_left pos.le (by exact_mod_cast hd)
  filter_upwards [lim.eventually (lt_mem_nhds (neg_neg_of_pos (half_pos pos)))] with n h
  intro good
  rw [if_pos (only n good)] at h
  linarith only [le,h]

end CutOverlaps.History.Junction.Witness.Windows.Rows
end
