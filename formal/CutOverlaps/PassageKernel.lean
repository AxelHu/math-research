import CutOverlaps.PassageDrift
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! A fixed countable family of unit Lipschitz tests with finite nets at all scales. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe

variable {K : Type*} [MetricSpace K] [CompactSpace K]

open BoundedContinuousFunction

def tests (K : Type*) [MetricSpace K] : Set (K →ᵇ ℝ) :=
  {f | (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f}

theorem compact : IsCompact (closure (tests K)) := by
  refine arzela_ascoli (Icc (-1) 1) isCompact_Icc _ (fun f x h =>
    abs_le.mp (h.1 x)) (fun x => Metric.equicontinuousAt_iff_pair.mpr ?_)
  intro ε h
  refine ⟨Metric.ball x (ε/2),Metric.ball_mem_nhds _ (half_pos h),?_⟩
  intro y hy z hz f
  have l : dist (f.val y) (f.val z) ≤ dist y z := by
    simpa using f.property.2.dist_le_mul y z
  exact lt_of_le_of_lt l ((dist_triangle y x z).trans_lt (by
    rw [dist_comm x z]
    exact (add_lt_add hy hz).trans_eq (add_halves ε)))

theorem net {δ : ℝ} (d : 0 < δ) :
    ∃ S ⊆ tests K, S.Finite ∧ ∀ φ : K → ℝ, (∀ x, |φ x| ≤ 1) →
      LipschitzWith 1 φ → ∃ f ∈ S, ∀ x, |φ x - f x| ≤ δ := by
  obtain ⟨S,t,a,c⟩ := Metric.finite_approx_of_totallyBounded
    ((compact (K:=K)).totallyBounded.subset (subset_closure (s:=tests K))) δ d
  refine ⟨S,t,a,fun φ b l => ?_⟩
  let g := mkOfCompact (⟨φ,l.continuous⟩ : C(K,ℝ))
  have h : g ∈ tests K := ⟨b,l⟩
  obtain ⟨f,hf,e⟩ := mem_iUnion₂.mp (c h)
  refine ⟨f,hf,fun x => ?_⟩
  exact Real.dist_eq _ _ ▸ (dist_coe_le_dist (f:=g) (g:=f) x).trans
    (Metric.mem_ball.mp e).le

theorem choose_family :
    ∃ C ⊆ tests K, C.Countable ∧ (1 : K →ᵇ ℝ) ∈ C ∧
      ∀ δ : ℝ, 0 < δ → ∃ S ⊆ C, S.Finite ∧
        ∀ φ : K → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
          ∃ f ∈ S, ∀ x, |φ x - f x| ≤ δ := by
  let r := fun n : ℕ => (1:ℝ)/(n+1)
  choose S t a c using fun n => net (K:=K) (show 0 < r n by unfold r; positivity)
  refine ⟨insert 1 (⋃ n, S n),insert_subset ?_ (iUnion_subset t),
    (countable_iUnion fun n => (a n).countable).insert _,mem_insert _ _,?_⟩
  · refine ⟨fun x => by simp,?_⟩
    exact LipschitzWith.of_dist_le_mul fun x y => by simp
  intro δ h
  have cv : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (cv.eventually (gt_mem_nhds h)).exists
  refine ⟨S n,(subset_iUnion S n).trans (subset_insert _ _),a n,fun φ b l => ?_⟩
  obtain ⟨f,hf,e⟩ := c n φ b l
  exact ⟨f,hf,fun x => (e x).trans hn.le⟩
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! A countable realization of the bounded Lipschitz distance for finite measures. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

def sample (K : Type*) [MetricSpace K] [CompactSpace K] : Set (K →ᵇ ℝ) :=
  Classical.choose (choose_family (K:=K))

instance samples_countable : Countable (sample K) :=
  (Classical.choose_spec (choose_family (K:=K))).2.1.to_subtype

instance samples_inhabited : Nonempty (sample K) :=
  ⟨⟨1,(Classical.choose_spec (choose_family (K:=K))).2.2.1⟩⟩

theorem sample_test {f : K →ᵇ ℝ} (hf : f ∈ sample K) :
    (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f :=
  (Classical.choose_spec (choose_family (K:=K))).1 hf

theorem sample_net {δ : ℝ} (d : 0 < δ) :
    ∃ S ⊆ sample K, S.Finite ∧ ∀ φ : K → ℝ, (∀ x, |φ x| ≤ 1) →
      LipschitzWith 1 φ → ∃ f ∈ S, ∀ x, |φ x - f x| ≤ δ :=
  (Classical.choose_spec (choose_family (K:=K))).2.2.2 δ d

variable [MeasurableSpace K] {μ ξ : Measure K}

def value (μ ξ : Measure K) (φ : K → ℝ) :=
  (∫ r, φ r ∂μ) - ∫ r, φ r ∂ξ

def gap (μ ξ : Measure K) : ℝ :=
  ⨆ f : sample K, |value μ ξ f.val|

omit [CompactSpace K] [MetricSpace K] in
theorem value_b [IsFiniteMeasure μ] [IsFiniteMeasure ξ] {φ : K → ℝ}
    (b : ∀ x, |φ x| ≤ 1) : |value μ ξ φ| ≤ μ.real univ + ξ.real univ := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simpa using bounded_integral (μ:=μ) b
  · simpa using bounded_integral (μ:=ξ) b

theorem gap_le {C : ℝ} (h : ∀ f ∈ sample K, |value μ ξ f| ≤ C) : gap μ ξ ≤ C :=
  ciSup_le (fun f => h f.val f.property)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ξ]

theorem gap_b : gap μ ξ ≤ μ.real univ + ξ.real univ :=
  gap_le fun _ h => value_b (sample_test h).1

theorem sample_le {f : K →ᵇ ℝ} (h : f ∈ sample K) : |value μ ξ f| ≤ gap μ ξ :=
  le_ciSup (f:=fun g : sample K => |value μ ξ g.val|)
    ⟨μ.real univ + ξ.real univ,by
      rintro _ ⟨g,rfl⟩
      exact value_b (sample_test g.property).1⟩ ⟨f,h⟩

theorem mass_le : |μ.real univ - ξ.real univ| ≤ gap μ ξ := by
  have h : (1 : K →ᵇ ℝ) ∈ sample K := (Classical.choose_spec (choose_family (K:=K))).2.2.1
  simpa [value] using (sample_le (μ:=μ) (ξ:=ξ) h)

theorem gap_nn : 0 ≤ gap μ ξ := (abs_nonneg _).trans mass_le
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! The countable supremum dominates every admissible test, even when the two masses differ. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable [MeasurableSpace K] [BorelSpace K] {μ ξ : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ξ] {φ ψ : K → ℝ}

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
theorem compare {δ : ℝ} (m : Measurable φ) (a : ∀ x, |φ x| ≤ 1)
    (l : Measurable ψ) (b : ∀ x, |ψ x| ≤ 1) (h : ∀ x, |φ x - ψ x| ≤ δ) :
    |value μ ξ φ| ≤ |value μ ξ ψ| + δ * (μ.real univ + ξ.real univ) := by
  have sub (ν : Measure K) [IsFiniteMeasure ν] :
      |(∫ r, φ r ∂ν) - ∫ r, ψ r ∂ν| ≤ δ * ν.real univ := by
    rw [←integral_sub (Bridge.unit_int m a) (Bridge.unit_int l b)]
    exact bounded_integral h
  have e : value μ ξ φ = value μ ξ ψ +
      (((∫ r, φ r ∂μ) - ∫ r, ψ r ∂μ) - ((∫ r, φ r ∂ξ) - ∫ r, ψ r ∂ξ)) := by
    unfold value
    ring
  rw [e,mul_add]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans
    (add_le_add (sub μ) (sub ξ))))

theorem all_le (a : ∀ x, |φ x| ≤ 1) (l : LipschitzWith 1 φ) :
    |value μ ξ φ| ≤ gap μ ξ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let M := μ.real univ + ξ.real univ
  have non : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  have p : 0 < M+1 := by positivity
  have d : 0 < ε/(M+1) := div_pos hε p
  obtain ⟨S,t,_,c⟩ := sample_net (K:=K) d
  obtain ⟨f,hf,e⟩ := c φ a l
  refine (compare l.continuous.measurable a f.continuous.measurable
    (sample_test (t hf)).1 e).trans (add_le_add (sample_le (t hf)) ?_)
  exact (mul_le_mul_of_nonneg_left (show M ≤ M+1 by linarith) d.le).trans_eq
    (div_mul_cancel₀ ε p.ne')
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! Computing the actual Jordan total variation from the integrals over measurable events. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {X : Type*} [MeasurableSpace X] {q : Measure X}

theorem variation (s : SignedMeasure X) {w : X → ℝ} (i : Integrable w q)
    (e : ∀ S, MeasurableSet S → s S = ∫ x in S, w x ∂q) :
    s.totalVariation.real univ = ∫ x, |w x| ∂q := by
  obtain ⟨S,m,h₁,h₂,e₁,e₂⟩ := s.toJordanDecomposition_spec
  have pos : 0 ≤ᵐ[q.restrict S] w := by
    refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter i.integrableOn ?_
    intro T t _
    rw [←e _ (t.inter m)]
    exact (VectorMeasure.restrict_le_restrict_iff _ _ m).mp h₁ (t.inter m) inter_subset_right
  have neg : 0 ≤ᵐ[q.restrict Sᶜ] (fun x => -w x) := by
    refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter i.neg.integrableOn ?_
    intro T t _
    rw [integral_neg,←e _ (t.inter m.compl),neg_nonneg]
    exact (VectorMeasure.restrict_le_restrict_iff _ _ m.compl).mp h₂
      (t.inter m.compl) inter_subset_right
  have pos_eq : (∫ x in S, |w x| ∂q) = ∫ x in S, w x ∂q :=
    integral_congr_ae (pos.mono fun _ h => abs_of_nonneg h)
  have neg_eq : (∫ x in Sᶜ, |w x| ∂q) = -(∫ x in Sᶜ, w x ∂q) := by
    rw [←integral_neg]
    exact integral_congr_ae (neg.mono fun _ h => abs_of_nonpos (neg_nonneg.mp h))
  rw [SignedMeasure.totalVariation,measureReal_add_apply,e₁,e₂,
    measureReal_def,measureReal_def,SignedMeasure.toMeasureOfZeroLE_apply s h₁ m .univ,
    SignedMeasure.toMeasureOfLEZero_apply s h₂ m.compl .univ,
    ENNReal.coe_toReal,ENNReal.coe_toReal]
  change s (S ∩ univ) + -s (Sᶜ ∩ univ) = _
  rw [inter_univ,inter_univ,e _ m,e _ m.compl,←pos_eq,←neg_eq]
  exact integral_add_compl m i.abs
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! Pointwise convergence on a fixed list of translated tests controls the full unshifted distance. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable [MeasurableSpace K] [BorelSpace K] [Group K]
    [IsIsometricSMul Kᵐᵒᵖ K] [IsTopologicalGroup K]
    {μ ξ : ℕ → Measure K} [∀ n, IsFiniteMeasure (μ n)] [∀ n, IsProbabilityMeasure (ξ n)]

theorem moving (g : ℕ → K)
    (h : ∀ f ∈ sample K, Tendsto (fun n => value (μ n) (ξ n)
      (fun r => f (r * (g n)⁻¹))) atTop (𝓝 0)) :
    Tendsto (fun n => gap (μ n) (ξ n)) atTop (𝓝 0) := by
  have one : (1 : K →ᵇ ℝ) ∈ sample K := (Classical.choose_spec (choose_family (K:=K))).2.2.1
  have mass : Tendsto (fun n => (μ n).real univ - 1) atTop (𝓝 0) := by
    simpa [value] using h 1 one
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨S,s,a,t⟩ := sample_net (K:=K) (show 0 < ε/8 by positivity)
  have tests : ∀ᶠ n in atTop, ∀ f ∈ S,
      |value (μ n) (ξ n) (fun r => f (r * (g n)⁻¹))| < ε/2 := by
    refine (eventually_all_finite a).mpr fun f hf => ?_
    simpa only [Real.dist_eq,sub_zero] using
      Metric.tendsto_nhds.mp (h f (s hf)) (ε/2) (by positivity)
  filter_upwards [tests,mass.eventually (gt_mem_nhds zero_lt_one)] with n tn hn
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg gap_nn]
  refine lt_of_le_of_lt (gap_le (C:=ε/2+ε/8*3) ?_) (by linarith)
  intro f hf
  have F := sample_test hf
  have fl : LipschitzWith 1 (fun r => f (r * g n)) := by
    simpa [Function.comp_def] using F.2.comp (isometry_mul_right (g n)).lipschitz
  obtain ⟨w,hw,q⟩ := t _ (fun _ => F.1 _) fl
  have est (r : K) : |f r - w (r * (g n)⁻¹)| ≤ ε/8 := by
    simpa using q (r * (g n)⁻¹)
  have wm : Measurable (fun r => w (r * (g n)⁻¹)) :=
    w.continuous.measurable.comp (measurable_id.mul measurable_const)
  refine (compare f.continuous.measurable F.1 wm
    (fun _ => (sample_test (s hw)).1 _) est).trans ?_
  refine add_le_add (tn w hw).le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show (ξ n).real univ = 1 from probReal_univ]
  change (μ n).real univ - 1 < 1 at hn
  linarith
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! A common conull set for the entire unit Lipschitz ball under both the independent and the original laws. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {p : Law A} {U : A → K} {ν : Measure (N U)}
    {n : ℕ} {a : A}

def error (p : Law A) (U : A → K) (a : A) (ν : Measure (N U)) (n : ℕ)
    (z : Bridge.Ends A) := gap (weighted p U n z) (phaseLaw U a ν n)

theorem error_m : Measurable (error p U a ν n) := by
  unfold error gap value
  refine Measurable.iSup (fun f : sample K => continuous_abs.measurable.comp
    (Measurable.sub ?_ measurable_const))
  simp_rw [rescale]
  exact (mass_m p n).mul (f.val.continuous.measurable.stronglyMeasurable.integral_kernel
    (κ:=posterior p U n)).measurable

variable [MeasurableSingletonClass A] [Countable A] [IsIsometricSMul Kᵐᵒᵖ K]
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem path_q (a : A) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    ∀ᵐ z ∂independent p, Tendsto (fun n => error p U a ν n (dropEnds n z)) atTop (𝓝 0) := by
  let ζ := Measure.haarMeasure
    (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts K)
  letI : IsProbabilityMeasure ζ := ⟨Measure.haarMeasure_self⟩
  have h : ∀ᵐ z ∂(independent p).prod ζ, ∀ f : sample K,
      Tendsto (fun n => contrast p U a ν f.val n (seen U n z)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun f => scalar_limit a tr pos gen
      f.val.continuous.measurable (sample_test f.property).1
  filter_upwards [Measure.ae_ae_of_ae_prod h] with z hz
  obtain ⟨g,w⟩ := hz.exists
  exact moving (μ:=fun n => weighted p U n (dropEnds n z)) (ξ:=phaseLaw U a ν)
    (fun n => g * travel U n z.2) fun f hf => w ⟨f,hf⟩

theorem path_p (a : A) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    ∀ᵐ x ∂p.μ, Tendsto (fun n => error p U a ν n (Bridge.ends n x)) atTop (𝓝 0) := by
  have h := p.domination.ae_le (path_q (ν:=ν) a tr pos gen)
  have mp : MeasurePreserving (CommonStates.Process.cut 0) p.μ p.pair :=
    ⟨CommonStates.Process.m_cut 0,rfl⟩
  filter_upwards [mp.quasiMeasurePreserving.ae h] with x hx
  simpa only [drop_cut] using hx
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! Scheffé's argument for the bounded Lipschitz error. The centered error is bounded by two even when the original density has no upper bound. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {p : Law A} {U : A → K} {ν : Measure (N U)}
    {n : ℕ} {a : A}

variable [IsProbabilityMeasure ν]

theorem error_control (z : Bridge.Ends A) :
    |massFn p n z - 1| ≤ error p U a ν n z ∧
      error p U a ν n z ≤ massFn p n z + 1 := by
  have l := mass_le (μ:=weighted p U n z) (ξ:=phaseLaw U a ν n)
  have h := gap_b (μ:=weighted p U n z) (ξ:=phaseLaw U a ν n)
  simpa only [weighted_mass,show (phaseLaw U a ν n).real univ = 1 from probReal_univ,error]
    using And.intro l h

theorem error_nn (z : Bridge.Ends A) : 0 ≤ error p U a ν n z := gap_nn

theorem error_i : Integrable (error p U a ν n) (independent p) := by
  refine ((mass_i p n).add (integrable_const 1)).mono'
    error_m.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (error_nn z)]
  exact (error_control z).2

variable [MeasurableSingletonClass A] [Countable A] [IsIsometricSMul Kᵐᵒᵖ K]
    [ν.IsHaarMeasure]

theorem decay (a : A) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    Tendsto (fun n => ∫ z, error p U a ν n z ∂independent p) atTop (𝓝 0) := by
  let F := fun n z => error p U a ν n (dropEnds n z) - (massFn p n (dropEnds n z) - 1)
  have m (n : ℕ) : Measurable (F n) :=
    (error_m.comp (drop_m n)).sub (((mass_m p n).comp (drop_m n)).sub measurable_const)
  have bd (n : ℕ) (z) : ‖F n z‖ ≤ (2:ℝ) := by
    have h := error_control (p:=p) (U:=U) (a:=a) (ν:=ν) (n:=n) (dropEnds n z)
    rw [Real.norm_eq_abs,abs_le]
    unfold F
    constructor <;> linarith [le_abs_self (massFn p n (dropEnds n z) - 1)]
  have cv : ∀ᵐ z ∂independent p, Tendsto (fun n => F n z) atTop (𝓝 0) := by
    filter_upwards [path_q (ν:=ν) a tr pos gen] with z h
    have zc : Tendsto (fun n => massFn p n (dropEnds n z) - 1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (error_control _).1) h
    simpa only [sub_zero,F] using h.sub zc
  have eq (n : ℕ) : (∫ z, F n z ∂independent p) = ∫ z, error p U a ν n z ∂independent p := by
    let f := fun z => error p U a ν n z - (massFn p n z - 1)
    have h := under_map (drop_mp p n) (show Measurable f from
      error_m.sub ((mass_m p n).sub measurable_const))
    refine Eq.trans h ?_
    unfold f
    have ii : Integrable (fun z => massFn p n z - 1) (independent p) :=
      (mass_i p n).sub (integrable_const _)
    rw [integral_sub error_i ii,
      integral_sub (mass_i p n) (integrable_const _),mass_total]
    simp
  have cv' := tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    (fun n => (m n).aestronglyMeasurable)
    (integrable_const (μ:=independent p) _) (fun n => ae_of_all _ (bd n)) cv
  simpa only [eq,integral_zero] using cv'
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! The input for the prescribed-length and multiple-gap corollaries follows from the source hypotheses. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {p : Law A} {U : A → K} {ν : Measure (N U)}
    {n : ℕ} {a : A}
variable [MeasurableSingletonClass A] [Countable A] [IsIsometricSMul Kᵐᵒᵖ K]
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem bridge (a : A) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    TwoEnds p U a ν (weighted p U) (error p U a ν) := by
  refine ⟨fun _ => ae_of_all _ fun _ => inferInstance,weighted_m p U,integrate_test p U,
    fun _ => error_i,decay a tr pos gen,?_⟩
  intro n
  exact ae_of_all _ fun z φ b l => all_le b l

omit [MeasurableSingletonClass A] [Countable A] [IsIsometricSMul Kᵐᵒᵖ K] [ν.IsHaarMeasure] in
theorem mass_path {z : ℕ → Bridge.Ends A}
    (h : Tendsto (fun n => error p U a ν n (z n)) atTop (𝓝 0)) :
    Tendsto (fun n => massFn p n (z n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs]; exact (error_control _).1) h

theorem mass_L1 (a : A) (ν : Measure (N U)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    Tendsto (fun n => ∫ z, |massFn p n z - 1| ∂independent p) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => ?_) (decay (ν:=ν) a tr pos gen)
  exact integral_mono ((mass_i p n).sub (integrable_const _)).abs error_i
    fun z => (error_control z).1
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! Normalization with completely free choices on the zero-density rows. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {p : Law A} {U : A → K} {ν : Measure (N U)}
    {n : ℕ} {a : A}

/-- A version of the conditional rotation law. Agreement is required
only where the density of the two ends is positive. -/
def Version (p : Law A) (U : A → K) (κ : ℕ → Bridge.Ends A → Measure K) :=
  ∀ n z, 0 < massFn p n z → κ n z = posterior p U n z

variable {κ : ℕ → Bridge.Ends A → Measure K} [∀ n z, IsProbabilityMeasure (κ n z)]
    [IsProbabilityMeasure ν]

theorem normalize_le (h : Version p U κ) (n : ℕ) (z : Bridge.Ends A) :
    gap (κ n z) (phaseLaw U a ν n) ≤ 2 * error p U a ν n z := by
  have c := (error_control (p:=p) (U:=U) (ν:=ν) (a:=a) (n:=n) z).1
  rcases (mass_nonneg p n z).eq_or_lt with hz | hz
  · rw [←hz] at c
    have q := gap_b (μ:=κ n z) (ξ:=phaseLaw U a ν n)
    simp only [probReal_univ] at q
    norm_num at c
    linarith
  rw [h n z hz]
  refine gap_le ?_
  intro f hf
  let A := ∫ x, f x ∂posterior p U n z
  have b : |A| ≤ 1 := by
    simpa [A] using bounded_integral (μ:=posterior p U n z) (sample_test hf).1
  have d : |(1 - massFn p n z) * A| ≤ error p U a ν n z := by
    rw [abs_mul,abs_sub_comm 1]
    exact (mul_le_of_le_one_right (abs_nonneg _) b).trans c
  have e : value (posterior p U n z) (phaseLaw U a ν n) f =
      value (weighted p U n z) (phaseLaw U a ν n) f + (1 - massFn p n z)*A := by
    unfold value A
    rw [rescale]
    ring
  rw [e,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (sample_le hf) d)

theorem normalize_path (h : Version p U κ) {z : ℕ → Bridge.Ends A}
    (cv : Tendsto (fun n => error p U a ν n (z n)) atTop (𝓝 0)) :
    Tendsto (fun n => gap (κ n (z n)) (phaseLaw U a ν n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => gap_nn) (fun n => normalize_le h n (z n))
    (by simpa using cv.const_mul 2)
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! The density of one prescribed intervening word with respect to the independent two ends. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] [Nonempty A] {p : Law A} {n : ℕ}

def segment (n : ℕ) (x : Path A) : Word A n := fun i => x i

omit [MeasurableSingletonClass A] [Countable A] [Nonempty A] in
theorem segment_m (n : ℕ) : Measurable (segment (A:=A) n) :=
  measurable_pi_lambda _ fun i : Fin n => measurable_pi_apply (i.val:ℤ)

def wordKernel (p : Law A) (n : ℕ) :=
  condDistrib (segment n) (Bridge.ends n) p.μ

instance word_prob (p : Law A) (n : ℕ) : IsMarkovKernel (wordKernel p n) := by
  unfold wordKernel
  infer_instance

def wordDensity (p : Law A) (w : Word A n) (z : Bridge.Ends A) :=
  ENNReal.ofReal (massFn p n z) * (wordKernel p n z) {w}

theorem wordDensity_m (p : Law A) (w : Word A n) : Measurable (wordDensity p w) :=
  (mass_m p n).ennreal_ofReal.mul ((wordKernel p n).measurable_coe (measurableSet_singleton w))

theorem word_event (p : Law A) (w : Word A n)
    {S : Set (Bridge.Ends A)} (hs : MeasurableSet S) :
    (∫⁻ z in S, wordDensity p w z ∂independent p) =
      p.μ {x | Bridge.ends n x ∈ S ∧ segment n x = w} := by
  let μ := p.μ.map (Bridge.ends n)
  let q := independent p
  have m := measurableSet_singleton w
  have h := (wordKernel p n).measurable_coe m
  have c : μ ⊗ₘ wordKernel p n =
      p.μ.map (fun x => (Bridge.ends n x,segment n x)) :=
    compProd_map_condDistrib (segment_m n).aemeasurable
  calc
    _ = ∫⁻ z in S, μ.rnDeriv q z * wordKernel p n z {w} ∂q := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top μ q)] with z hz
      unfold wordDensity massFn
      rw [ENNReal.ofReal_toReal hz.ne]
    _ = ∫⁻ z in S, wordKernel p n z {w} ∂μ := setLIntegral_rnDeriv_mul (ends_ac p n)
      h.aemeasurable hs
    _ = _ := by
      rw [←Measure.compProd_apply_prod hs m,c,Measure.map_apply
        ((Bridge.ends_m n).prodMk (segment_m n)) (hs.prod m)]
      rfl
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! Integrated and pathwise statements for every measurable version on the zero-density set. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {p : Law A} {U : A → K} {ν : Measure (N U)}
    {n : ℕ} {a : A}

variable {κ : ℕ → ProbabilityTheory.Kernel (Bridge.Ends A) K} [∀ n, IsMarkovKernel (κ n)]

omit [IsTopologicalGroup K] [Group K] [∀ n, IsMarkovKernel (κ n)] in
theorem kernel_m (η : Measure K) (n : ℕ) [IsSFiniteKernel (κ n)] :
    Measurable fun z => gap (κ n z) η := by
  unfold gap value
  exact Measurable.iSup fun f : sample K => continuous_abs.measurable.comp
    ((f.val.continuous.measurable.stronglyMeasurable.integral_kernel
      (κ:=κ n)).measurable.sub measurable_const)

variable [MeasurableSingletonClass A] [Countable A] [IsIsometricSMul Kᵐᵒᵖ K]
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem versions (a : A) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K))
    (h : Version p U (fun n z => κ n z)) :
    Tendsto (fun n => ∫ z, gap (κ n z) (phaseLaw U a ν n) ∂independent p) atTop (𝓝 0) ∧
    (∀ᵐ z ∂independent p, Tendsto (fun n => gap (κ n (dropEnds n z)) (phaseLaw U a ν n))
      atTop (𝓝 0)) ∧
    (∀ᵐ x ∂p.μ, Tendsto (fun n => gap (κ n (Bridge.ends n x)) (phaseLaw U a ν n))
      atTop (𝓝 0)) := by
  refine ⟨?_,?_,?_⟩
  · refine squeeze_zero (fun _ => integral_nonneg fun _ => gap_nn) (fun n => ?_)
      (show Tendsto (fun n => 2 * ∫ z, error p U a ν n z ∂independent p)
        atTop (𝓝 0) from by simpa using (decay (ν:=ν) a tr pos gen).const_mul 2)
    rw [←integral_const_mul]
    have i : Integrable (fun z => 2 * error p U a ν n z) (independent p) :=
      error_i.const_mul _
    exact integral_mono (i.mono' (kernel_m _ n).aestronglyMeasurable (ae_of_all _ fun z =>
      by rw [Real.norm_eq_abs,abs_of_nonneg gap_nn]; exact normalize_le h n z))
      i (normalize_le h n)
  · filter_upwards [path_q (ν:=ν) a tr pos gen] with z hz
    exact normalize_path (z:=fun n => dropEnds n z) h hz
  filter_upwards [path_p (ν:=ν) a tr pos gen] with x hx
  exact normalize_path (z:=fun n => Bridge.ends n x) h hx
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! Identifying the finite kernel with the sum of weighted atoms indexed by all intervening words. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] [Nonempty A] {p : Law A} {n : ℕ}

variable [Group K] [MeasurableSpace K] [BorelSpace K]

omit [Group K] [CompactSpace K] in
theorem push_countable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (μ : Measure X) (F : X → K) :
    μ.map F = Measure.sum fun w => μ {w} • Measure.dirac (F w) := by
  have h := Measure.map_sum (m:=fun w => μ {w} • Measure.dirac w)
    (measurable_of_countable F).aemeasurable
  simpa only [Measure.sum_smul_dirac,Measure.map_smul,Measure.map_dirac] using h

theorem word_formula (p : Law A) (U : A → K) (n : ℕ) :
    ∀ᵐ z ∂independent p, weighted p U n z =
      Measure.sum fun w : Word A n => wordDensity p w z • Measure.dirac (wordValue U w) := by
  have m : Measurable (wordValue U (n:=n)) := measurable_of_countable _
  have h : ∀ᵐ z ∂p.μ.map (Bridge.ends n), posterior p U n z =
      (wordKernel p n z).map (wordValue U) := by
    have h := condDistrib_comp (mβ:=inferInstance) (Bridge.ends n)
      (μ:=p.μ) (segment_m n).aemeasurable m
    filter_upwards [h] with z hz
    rw [Kernel.map_apply _ m] at hz
    exact hz
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (independent p) h] with z hz
  let d := ENNReal.ofReal (massFn p n z)
  have e : weighted p U n z = (d • wordKernel p n z).map (wordValue U) := by
    rw [Measure.map_smul]
    change d • posterior p U n z = _
    by_cases k : (p.μ.map (Bridge.ends n)).rnDeriv (independent p) z = 0
    · simp [d,massFn,k]
    exact congrArg (d • ·) (hz k)
  rw [e,push_countable]
  rfl
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! The two-ends mixing coefficient is half the integrated density error, with total variation defined by the Jordan decomposition. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A]

def beta (p : Law A) (n : ℕ) :=
  ((p.μ.map (Bridge.ends n)).toSignedMeasure -
    (independent p).toSignedMeasure).totalVariation.real univ / 2

theorem beta_eq (p : Law A) (n : ℕ) :
    beta p n = (∫ z, |massFn p n z - 1| ∂independent p) / 2 := by
  unfold beta
  have i : Integrable (fun z => massFn p n z - 1) (independent p) :=
    (mass_i p n).sub (integrable_const _)
  refine congrArg (· / (2:ℝ)) (variation _ i ?_)
  intro S h
  rw [Measure.toSignedMeasure_sub_apply h,integral_sub (mass_i p n).integrableOn
    (integrable_const _),mass_real _ _ h,setIntegral_const,smul_eq_mul,mul_one]

variable [Group K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    {p : Law A} {U : A → K} [MeasurableSingletonClass A] [Countable A]
    [IsIsometricSMul Kᵐᵒᵖ K]

theorem beta_zero (a : A) (ν : Measure (N U)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    Tendsto (beta p) atTop (𝓝 0) := by
  have h := (mass_L1 a ν tr pos gen).div_const 2
  rw [zero_div] at h
  exact h.congr (fun n => (beta_eq p n).symm)
end Probe
end CutOverlaps.History.Junction.Rotor
end
