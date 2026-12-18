import ConditionalPowers.CoveredSlope
import Mathlib.Data.Finset.Max

/-! The source-side maximal-separation argument of Section 5. A uniform
lower mass estimate provides a finite net with a quantitative bound,
even if the set being covered is neither closed nor measurable. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal

namespace ConditionalPowers.MassPacking

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Split off a finite maximal separated net using the available mass at
half the covering radius. -/
theorem cover_of_mass (ν : Measure X) [IsFiniteMeasure ν] (s : Set X)
    {r : ℝ} {t : ℝ≥0∞} (ht : t≠0) (ht' : t≠∞)
    (mass : ∀ x∈s, t≤ν (ball x (r/2))) :
    ∃ C : Finset X, (∀ x∈C, x∈s) ∧ s⊆⋃ x∈C, ball x r ∧
      ((C.card:ℝ≥0∞)*t)≤ν univ := by
  classical
  let Good (C : Finset X) : Prop := (∀ x∈C, x∈s) ∧
    ∀ x∈C, ∀ y∈C, x≠y → r≤dist x y
  have cap (C : Finset X) (hv : Good C) : (C.card:ℝ≥0∞)*t≤ν univ := by
    have disj : (C : Set X).PairwiseDisjoint (fun x => ball x (r/2)) := by
      intro a ha b hb ne
      change Disjoint (ball a (r/2)) (ball b (r/2))
      rw [Set.disjoint_left]
      intro z hz hz'
      linarith [hv.2 a ha b hb ne,mem_ball.mp hz,mem_ball.mp hz',dist_triangle_right a b z,
        dist_comm a z,dist_comm b z]
    calc
      _ = ∑ _x∈C,t := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ x∈C,ν (ball x (r/2)) := Finset.sum_le_sum fun x hx => mass x (hv.1 x hx)
      _ = ν (⋃ x∈C, ball x (r/2)) :=
        (measure_biUnion_finset disj (fun _ _ => measurableSet_ball)).symm
      _ ≤ _ := measure_mono (subset_univ _)
  have finV : ν univ/t≠∞ := ENNReal.div_ne_top (measure_ne_top _ _) ht
  obtain ⟨N,hN⟩ := exists_nat_gt ((ν univ/t).toReal)
  have size (C : Finset X) (hv : Good C) : C.card<N := by
    have e := (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht')).mpr (cap C hv)
    have e' := ENNReal.toReal_mono finV e
    exact_mod_cast ((by simpa [ENNReal.toReal_natCast] using e' :
      (C.card:ℝ)≤(ν univ/t).toReal).trans_lt hN)
  let cards := (Finset.range N).filter (fun n => ∃ C : Finset X, Good C ∧ C.card=n)
  have hn : cards.Nonempty := by
    have h : Good ∅ := by simp [Good]
    exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (size ∅ h),⟨∅,h,rfl⟩⟩⟩
  obtain ⟨n,hn',maximal⟩ := Finset.exists_max_image cards id hn
  obtain ⟨_,C,hC,hcard⟩ := Finset.mem_filter.mp hn'
  refine ⟨C,hC.1,?_,cap C hC⟩
  intro z hz
  by_contra miss
  have sep (x : X) (hx : x∈C) : r≤dist z x := by
    apply le_of_not_gt
    exact fun hp => miss (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,mem_ball.mpr hp⟩⟩)
  have new : z∉C := by
    intro hzC
    by_cases h : 0<r
    · exact miss (mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hzC,mem_ball_self h⟩⟩)
    · have v : ν (ball z (r/2))=0 := by
        rw [ball_eq_empty.mpr (by linarith),measure_empty]
      exact ht ((nonpos_iff_eq_zero.mp (le_trans (mass z hz) v.le)))
  let C' := insert z C
  have hC' : Good C' := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact hz
      · exact hC.1 x h
    · intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with rfl|h <;> rcases Finset.mem_insert.mp hy with rfl|h'
      · exact (ne rfl).elim
      · exact sep y h'
      · rw [dist_comm]; exact sep x h
      · exact hC.2 x h y h' ne
  have e' : C'.card∈cards := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (size C' hC'),⟨C',hC',rfl⟩⟩
  have contra := maximal C'.card e'
  change C'.card≤n at contra
  have more : C'.card=C.card+1 := Finset.card_insert_of_notMem new
  omega

end ConditionalPowers.MassPacking

namespace ConditionalPowers.MassPacking

open FibreMeasure CoveredSlope

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
private lemma open_ball_mass_gt (ν : Measure X) (r : ℝ) (t : ℝ≥0∞) :
    IsOpen {x | t<ν (ball x r)} := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  let f (u : ℝ) := ball x (r-exp (-u))
  have mon : Monotone f := fun a b hab => ball_subset_ball (by
    have h := Real.exp_le_exp.mpr (neg_le_neg hab); linarith)
  have e : (⋃ u, f u)=ball x r := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu⟩ := mem_iUnion.mp hy
      exact ball_subset_ball (by have := exp_pos (-u); linarith) hu
    · intro hy
      have H := mem_ball.mp hy
      have δ : 0<(r-dist y x)/2 := by linarith
      refine mem_iUnion.mpr ⟨-log ((r-dist y x)/2),?_⟩
      change dist y x < r-exp (- -log ((r-dist y x)/2))
      rw [neg_neg,exp_log δ]
      linarith
  have h := mon.measure_iUnion (μ:=ν)
  rw [e] at h
  have hh : t < ⨆ u, ν (f u) := h ▸ hx
  obtain ⟨u,hu⟩ := lt_iSup_iff.mp hh
  refine ⟨exp (-u),exp_pos _,?_⟩
  intro y hy
  have inc : f u⊆ball y r := by
    intro z hz
    have hz' : dist z x < r-exp (-u) := hz
    have hy' := mem_ball.mp hy
    apply mem_ball.mpr
    linarith [dist_triangle_right z y x]
  exact hu.trans_le (measure_mono inc)

private def good (ν : Measure X) (q : ℝ) (N : ℕ) : Set X :=
  ⋂ j : ℕ, if N≤j then {x | ENNReal.ofReal (dyadic j^q)<ν (ball x (dyadic j))} else univ

private lemma good_measurable (ν : Measure X) (q : ℝ) (N : ℕ) :
    MeasurableSet (good ν q N) := by
  apply MeasurableSet.iInter
  intro n
  split_ifs
  · exact (open_ball_mass_gt ν _ _).measurableSet
  · exact MeasurableSet.univ

omit [BorelSpace X] in
private lemma good_characterize (ν : Measure X) (q : ℝ) (N : ℕ) (x : X) :
    x∈good ν q N ↔ ∀ j≥N, ENNReal.ofReal (dyadic j^q)<ν (ball x (dyadic j)) := by
  simp only [good,mem_iInter]
  constructor
  · intro h j hj
    simpa only [if_pos hj,mem_setOf_eq] using h j
  · intro h j
    by_cases hj : N≤j
    · simpa only [if_pos hj,mem_setOf_eq] using h j hj
    · simp [hj]

private lemma dyadic_pos' (n : ℕ) : 0<dyadic n := by unfold dyadic; positivity

omit [BorelSpace X] in
/-- Exact dimensionality supplies a countable full-mass family of measurable
pieces with uniform lower mass against any strictly larger exponent. -/
theorem ae_countable_uniform_lower (ν : Measure X) [IsFiniteMeasure ν]
    [SecondCountableTopology X] {t q : ℝ} (ht : exactLocal ν t) (hq : t<q) :
    ∀ᵐ x ∂ν, ∃ N, x∈good ν q N := by
  filter_upwards [ht,Measure.support_mem_ae (μ:=ν)] with x h hx
  have pow : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have scale : Tendsto dyadic atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨pow,Eventually.of_forall dyadic_pos'⟩
  have e := scale (h.eventually_lt_const hq)
  have small := pow.eventually_lt_const (zero_lt_one : (0:ℝ)<1)
  have tale : ∀ᶠ j in atTop, ENNReal.ofReal (dyadic j^q)<ν (ball x (dyadic j)) := by
    filter_upwards [e,small] with j hJ hlt
    have hr := dyadic_pos' j
    have hv : 0<ν.real (ball x (dyadic j)) :=
      ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hx _ (ball_mem_nhds _ hr)).ne'
        (measure_ne_top _ _)
    change localSlope ν x (dyadic j)<q at hJ
    rw [localSlope,div_lt_iff_of_neg (log_neg hr hlt),←log_rpow hr] at hJ
    have e' := (log_lt_log_iff (rpow_pos_of_pos hr _) hv).mp hJ
    have e'' := ENNReal.ofReal_lt_ofReal_iff hv |>.mpr e'
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at e''
  obtain ⟨N,hN⟩ := eventually_atTop.1 tale
  exact ⟨N,(good_characterize ν q N x).2 hN⟩

end ConditionalPowers.MassPacking

namespace ConditionalPowers.MassPacking

open FibreMeasure CoveredSlope

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Convert exact source dimension to the concrete countable family of
source-cover budgets used in the dyadic fibre argument. The source sets
may be unbounded and need not be compact. -/
theorem source_covers_of_exact (ν : Measure X) [IsFiniteMeasure ν] [SecondCountableTopology X]
    {t p : ℝ} (ht : exactLocal ν t) (hp : t<p) :
    ∃ (S : ℕ → Set X) (C : ℕ → ℕ → Finset X), (∀ N, MeasurableSet (S N)) ∧
      (∀ᵐ x ∂ν, ∃ N, x∈S N) ∧
      (∀ N m, S N⊆⋃ x∈C N m, ball x (dyadic (m+1))) ∧
      ∀ N, (∑' m, ((C N m).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (m+1)^p))≠∞ := by
  let q := (t+p)/2
  have tq : t<q := by dsimp [q]; linarith
  have qp : q<p := by dsimp [q]; linarith
  let S := good ν q
  have covers N m : ∃ C : Finset X, S N⊆⋃ x∈C,ball x (dyadic (m+1)) ∧
      ((C.card:ℝ≥0∞)*ENNReal.ofReal (dyadic (N+m+2)^q))≤ν univ := by
    have hPos : 0<dyadic (N+m+2)^q := rpow_pos_of_pos (dyadic_pos' _) _
    have mass (x : X) (hx : x∈S N) :
        ENNReal.ofReal (dyadic (N+m+2)^q)≤ν (ball x (dyadic (m+1)/2)) := by
      have hX := (good_characterize ν q N x).1 hx (N+m+2) (by omega)
      refine hX.le.trans (measure_mono (ball_subset_ball ?_))
      have hh : dyadic (N+m+2)≤dyadic (m+2) := by
        unfold dyadic
        rw [←rpow_natCast,←rpow_natCast]
        exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by exact_mod_cast (show m+2≤N+m+2 by omega))
      have eq : dyadic (m+2)=dyadic (m+1)/2 := by simp [dyadic,pow_succ,div_eq_mul_inv]
      exact hh.trans_eq eq
    obtain ⟨C,_,hc,hcost⟩ := cover_of_mass ν (S N)
      (ENNReal.ofReal_ne_zero_iff.mpr hPos) ENNReal.ofReal_ne_top mass
    exact ⟨C,hc,hcost⟩
  choose C hcov hcost using covers
  refine ⟨S,C,good_measurable ν q,ae_countable_uniform_lower ν ht tq,hcov,?_⟩
  intro N
  let A := ENNReal.ofReal (dyadic (N+1)^q)
  have A₀ : A≠0 := ENNReal.ofReal_ne_zero_iff.mpr (rpow_pos_of_pos (dyadic_pos' _) _)
  have Afin : A≠∞ := ENNReal.ofReal_ne_top
  have Ai : A⁻¹≠∞ := ENNReal.inv_ne_top.mpr A₀
  have bound (m : ℕ) : ((C N m).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (m+1)^p) ≤
      (A⁻¹*ν univ)*ENNReal.ofReal (dyadic (m+1)^(p-q)) := by
    let r := dyadic (m+1)
    have hr : 0<r := dyadic_pos' _
    have eq₁ : ENNReal.ofReal (dyadic (N+m+2)^q) = A*ENNReal.ofReal (r^q) := by
      have eq : dyadic (N+m+2) = dyadic (N+1)*dyadic (m+1) := by
        simp only [dyadic,←pow_add]
        congr 1
        omega
      rw [eq,mul_rpow (dyadic_pos' _).le hr.le,ENNReal.ofReal_mul (rpow_nonneg (dyadic_pos' _).le _)]
    have eq₂ : ENNReal.ofReal (r^p) = ENNReal.ofReal (r^q)*ENNReal.ofReal (r^(p-q)) := by
      rw [←ENNReal.ofReal_mul (rpow_nonneg hr.le _),←rpow_add hr,show q+(p-q)=p by ring]
    have cost := hcost N m
    rw [eq₁,mul_left_comm] at cost
    have uc := mul_le_mul_right cost A⁻¹
    rw [ENNReal.inv_mul_cancel_left A₀ Afin] at uc
    change ((C N m).card:ℝ≥0∞)*ENNReal.ofReal (r^p)≤_
    rw [eq₂,←mul_assoc]
    exact mul_le_mul_left uc _
  have δ : 0<p-q := sub_pos.mpr qp
  let a := ENNReal.ofReal ((1/2:ℝ)^(p-q))
  have hlt : a<1 := by
    unfold a
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr (rpow_lt_one (by norm_num) (by norm_num) δ)
  have eq (m : ℕ) : ENNReal.ofReal (dyadic (m+1)^(p-q)) = a^(m+1) := by
    simp only [dyadic,a,←ENNReal.ofReal_pow (rpow_nonneg (by norm_num : 0≤(1/2:ℝ)) _)]
    rw [←rpow_natCast,←rpow_mul (by norm_num : 0≤(1/2:ℝ)),mul_comm,rpow_mul (by norm_num : 0≤(1/2:ℝ)),rpow_natCast]
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum bound)
  simp_rw [eq]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top Ai (measure_ne_top _ _))
    (ENNReal.mul_ne_top (ne_top_of_lt (hlt.trans ENNReal.one_lt_top))
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hlt).ne'))

end ConditionalPowers.MassPacking
