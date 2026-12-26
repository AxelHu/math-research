import CutOverlaps.JunctionConditional

/-! The genuine point posterior is absolutely continuous with
respect to the marginal. Its support lies in the state room. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {S : Similarities A E}
  [Countable A] [MeasurableSingletonClass A] [Nonempty A]

namespace Similarities

def pointLaw (S : Similarities A E) (p : Law A) (z : Stream A) :=
  (p.fresh z).map S.Y

instance pointLaw_prob (S : Similarities A E) (p : Law A) (z : Stream A) :
    IsProbabilityMeasure (S.pointLaw p z) :=
  Measure.isProbabilityMeasure_map S.measurable.aemeasurable

variable [BorelSpace E] [FiniteDimensional ℝ E]

theorem pointLaw_ac (S : Similarities A E) (p : Law A) :
    ∀ᵐ z ∂p.pasts, S.pointLaw p z ≪ S.measure p := by
  have m : Measurable (fun x => (past x,S.Y x)) := past_m.prodMk S.measurable
  have e : (fun x => (past x,S.Y x)) ∘ splice 0 =
      (Prod.map past S.Y : Path A × Path A → _) := by
    funext u
    exact Prod.ext (MetricFactor.splice_past _ _)
      (S.causal _ _ (by funext i; simp [splice]))
  have a := p.ac.map m
  rw [joint,Measure.map_map m (measurable_splice _),e,
    ←Measure.map_prod_map p.μ p.μ past_m S.measurable,
    ←Density.posterior_joint past_m S.measurable,←Measure.compProd_const] at a
  haveI : IsMarkovKernel ((Slice.posterior p.μ past).map S.Y) :=
    ProbabilityTheory.Kernel.IsMarkovKernel.map _ S.measurable
  filter_upwards [a.kernel_of_compProd] with z hz
  rw [ProbabilityTheory.Kernel.map_apply _ S.measurable] at hz
  exact hz

theorem pointLaw_le (S : Similarities A E) (p : Law A) :
    ∀ᵐ z ∂p.pasts, affineSpan ℝ (S.pointLaw p z).support ≤ p.room S.Y (p.left z) := by
  have b : ∀ᵐ z ∂p.pasts, ∀ s : ℕ, ∀ᵐ x ∂p.fresh z,
      x ∈ p.cell s → S.Y x ∈ p.room S.Y s :=
    ae_all_iff.mpr fun s => Slice.conditional_ae past_m (p.room_carries S.measurable s)
  letI := upgradeStandardBorel (Stream A)
  filter_upwards [Slice.realized (μ := p.μ) past_m,b] with z hz bz
  have c := (p.room S.Y (p.left z)).closed_of_finiteDimensional
  apply affineSpan_le.mpr
  apply Measure.support_subset_of_isClosed c
  apply (ae_map_iff S.measurable.aemeasurable c.measurableSet).mpr
  filter_upwards [hz,bz (p.left z)] with x hx bx
  exact bx (congrArg p.left hx)

end Similarities

end CutOverlaps.History.Junction
end

/-! A fixed affine subspace containing a point posterior almost
surely must contain the room of the corresponding common state.
Otherwise those pasts would give a positive event with smaller hull. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {S : Similarities A E}
  [Countable A] [MeasurableSingletonClass A] [Nonempty A]

namespace Similarities

variable [BorelSpace E] [FiniteDimensional ℝ E]

theorem fixed_hull (S : Similarities A E) (p : Law A) (L : AffineSubspace ℝ E) (s : ℕ) :
    ∀ᵐ z ∂p.pasts, p.left z = s → affineSpan ℝ (S.pointLaw p z).support = L →
      p.room S.Y s ≤ L := by
  letI := upgradeStandardBorel (Stream A)
  let B := S.Y ⁻¹' (L : Set E)
  have m : MeasurableSet B := S.measurable L.closed_of_finiteDimensional.measurableSet
  let D := {z | p.left z = s ∧ p.fresh z Bᶜ = 0}
  have md : MeasurableSet D :=
    (p.left_m (measurableSet_singleton s)).inter
      ((p.fresh.measurable_coe m.compl) (measurableSet_singleton 0))
  have lift (z : Stream A) (u : p.left z = s) (e : affineSpan ℝ (S.pointLaw p z).support = L) :
      z ∈ D := by
    have a : ∀ᵐ y ∂S.pointLaw p z, y ∈ L :=
      (show ∀ᵐ y ∂S.pointLaw p z, y ∈ (S.pointLaw p z).support from
        Measure.support_mem_ae).mono fun _ hy => e ▸ subset_affineSpan ℝ _ hy
    exact ⟨u,ae_iff.mp (ae_of_ae_map S.measurable.aemeasurable a)⟩
  by_cases z : p.pasts D = 0
  · filter_upwards [show ∀ᵐ w ∂p.pasts, w ∉ D from ae_iff.mpr (by simpa using z)]
      with w hw u e
    exact False.elim (hw (lift w u e))
  let T := past ⁻¹' D
  have mt : MeasurableSet T := past_m md
  have t : Seen past T := ⟨mt,fun x y e hx => show past y ∈ D from e ▸ hx⟩
  have sub : T ⊆ p.cell s := fun _ h => h.1
  have pos : p.μ T ≠ 0 := by rwa [Law.pasts,Measure.map_apply past_m md] at z
  have hs : s ∈ p.active := fun h => pos (measure_mono_null sub h)
  have a : ∀ᵐ w ∂p.pasts, ∀ᵐ x ∂p.fresh w, x ∈ Tᶜ ∪ B := by
    filter_upwards [Slice.realized (μ := p.μ) past_m] with w hw
    by_cases hw' : w ∈ D
    · exact (show ∀ᵐ x ∂p.fresh w, x ∈ B from ae_iff.mpr hw'.2).mono fun _ hx => Or.inr hx
    filter_upwards [hw] with x hx
    exact Or.inl (show past x ∉ D by rw [hx]; exact hw')
  have b := Measure.ae_comp_of_ae_ae (mt.compl.union m) a
  rw [p.regroup] at b
  have h := (geometry p S.code S.measurable).2.2 s hs T t sub pos L
    (b.mono fun _ hx h => hx.resolve_left (not_not.mpr h))
  exact ae_of_all _ fun _ _ _ => h

end Similarities

end CutOverlaps.History.Junction
end

/-! The affine span of the actual conditional point support. This
proof uses reverse domination and the past-event hull theorem, so
it proves the state and one-state versions at once. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {S : Similarities A E}
  [Countable A] [MeasurableSingletonClass A] [Nonempty A]

namespace Similarities

variable [BorelSpace E] [FiniteDimensional ℝ E]

theorem past_room (S : Similarities A E) (p : Law A) :
    ∀ᵐ z ∂p.pasts, affineSpan ℝ (S.pointLaw p z).support = p.room S.Y (p.left z) := by
  let I := Hulls.possible (S.measure p)
  haveI : Countable I := (Hulls.countable _).to_subtype
  have all : ∀ᵐ z ∂p.pasts, ∀ L : I, ∀ s, p.left z = s →
      affineSpan ℝ (S.pointLaw p z).support = L.val → p.room S.Y s ≤ L.val :=
    ae_all_iff.mpr fun L => ae_all_iff.mpr fun s => S.fixed_hull p L.val s
  filter_upwards [S.pointLaw_le p,S.pointLaw_ac p,all] with z hz az ez
  exact le_antisymm hz (ez ⟨_,S.pointLaw p z,inferInstance,az,rfl⟩ _ rfl rfl)

end Similarities

namespace IntegrableWords

theorem full_span [BorelSpace E] [FiniteDimensional ℝ E] (d : IntegrableWords p S) :
    ∀ᵐ z ∂p.pasts, affineSpan ℝ (S.pointLaw p z).support = S.carrier p := by
  have a : ∀ᵐ z ∂p.pasts, p.left z ∈ p.active :=
    (ae_map_iff past_m.aemeasurable
      (p.left_m (Set.to_countable p.active).measurableSet)).mpr p.active_ae
  filter_upwards [a,S.past_room p] with z hz ez
  exact ez.trans (d.single_hull hz)

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! A trapping ball about any chosen origin, simultaneously in
the ambient space and in every invariant orthogonal quotient. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable (d : IntegrableWords p S)
include d

omit [FiniteDimensional ℝ E] in
theorem loss_floor : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ -Real.log (S.ρ i) := by
  obtain ⟨r,rp,rs,h⟩ := d.uniform
  exact ⟨-Real.log r,neg_pos.mpr (Real.log_neg rp rs),
    fun i => neg_le_neg (Real.log_le_log (S.pos i) (h i))⟩

omit [FiniteDimensional ℝ E] in
theorem ball_data (z : E) :
    ∃ R : ℝ, 1 ≤ R ∧ (∀ x, dist (S.Y x) z ≤ R) ∧
      ∀ a, S.ρ a * R + dist (S.f a z) z ≤ R := by
  obtain ⟨r,rp,rs,u⟩ := d.uniform
  obtain ⟨B,b,h⟩ := d.bounded
  let H := B + ‖z‖
  have h0 : 0 ≤ H := add_nonneg b.le (norm_nonneg _)
  have c (x) : dist (S.Y x) z ≤ H := (dist_le_norm_add_norm _ _).trans (add_le_add (h x) le_rfl)
  have t (a : A) : dist (S.f a z) z ≤ 2 * H := by
    let x : Path A := fun _ => a
    have e : S.Y x = S.f a (S.Y (shift 1 x)) := S.code x
    apply (dist_triangle _ (S.Y x) _).trans
    refine (add_le_add ?_ (c x)).trans_eq (two_mul _).symm
    rw [e,S.similarity,dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg (S.small a).le).trans (c _)
  have g := sub_pos.mpr rs
  let R := 1 + 2 * H / (1-r)
  have pos : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have e : (1-r) * R = (1-r) + 2 * H := by
    unfold R
    rw [mul_add,mul_one,mul_div_cancel₀ _ g.ne']
  have nr : 0 ≤ R := zero_le_one.trans pos
  refine ⟨R,pos,fun x => (c x).trans (by nlinarith [mul_nonneg rp.le nr]),?_⟩
  intro a
  exact (add_le_add (mul_le_mul_of_nonneg_right (u a) nr) (t a)).trans (by nlinarith)

theorem trapping (z : E) :
    ∃ R : ℝ, 1 ≤ R ∧ (∀ x, dist (S.Y x) z ≤ R) ∧
      (∀ w y, dist y z ≤ R → dist (points S.f w y) z ≤ R) ∧
      ∀ V : Submodule ℝ E, (∀ a, direction (S.f a) V = V) →
        ∀ w y, dist (proj V y) (proj V z) ≤ R →
          dist (proj V (points S.f w y)) (proj V z) ≤ R := by
  obtain ⟨R,r,h,b⟩ := d.ball_data z
  refine ⟨R,r,h,?_,?_⟩
  · intro w y e
    induction w with
    | nil => exact e
    | cons a w ih =>
      refine (dist_triangle _ (S.f a z) _).trans (le_trans ?_ (b a))
      change dist (S.f a (points S.f w y)) _ + _ ≤ _
      rw [S.similarity]
      exact add_le_add (mul_le_mul_of_nonneg_left ih (S.pos a).le) le_rfl
  intro V v w y e
  induction w with
  | nil => exact e
  | cons a w ih =>
    refine (dist_triangle _ (proj V (S.f a z)) _).trans (le_trans ?_ (b a))
    change dist (proj V (S.f a (points S.f w y))) _ + _ ≤ _
    rw [S.projected_step a (v a)]
    refine add_le_add (mul_le_mul_of_nonneg_left ih (S.pos a).le) ?_
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact projection_bound _ _

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! The finite-system input in the notation of the theorem. Only
translations, orthogonal maps and strict ratios are supplied. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure SimInput (A E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  b : A → E
  U : A → E ≃ₗᵢ[ℝ] E
  r : A → ℝ
  pos : ∀ a, 0 < r a
  small : ∀ a, r a < 1

namespace SimInput
variable (g : SimInput A E)

def f (a : A) : E ≃ᵃ[ℝ] E :=
  ((g.U a).toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E (g.r a)
    (g.pos a).ne')).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (g.b a))

theorem act (a : A) (x : E) : g.f a x = g.b a + g.r a • g.U a x := rfl

theorem linear (a : A) (x : E) : (g.f a).linear x = g.r a • g.U a x := rfl

theorem similarity (a : A) (x y : E) : dist (g.f a x) (g.f a y) = g.r a * dist x y := by
  rw [g.act,g.act,dist_add_left,dist_smul₀,Real.norm_of_nonneg (g.pos a).le,
    (g.U a).isometry.dist_eq]

theorem rotation (a : A) (V : Submodule ℝ E) :
    direction (g.f a) V = V.map (g.U a).toLinearEquiv.toLinearMap := by
  change V.map (g.f a).linear.toLinearMap = _
  ext x
  constructor
  · intro h
    obtain ⟨y,m,rfl⟩ := Submodule.mem_map.mp h
    refine Submodule.mem_map.mpr ⟨g.r a • y,V.smul_mem _ m,?_⟩
    change g.U a _ = (g.f a).linear y
    rw [g.linear,map_smul]
  intro h
  obtain ⟨y,m,rfl⟩ := Submodule.mem_map.mp h
  refine Submodule.mem_map.mpr ⟨(g.r a)⁻¹ • y,V.smul_mem _ m,?_⟩
  change (g.f a).linear _ = g.U a y
  rw [g.linear,map_smul,smul_inv_smul₀ (g.pos a).ne']

theorem word_dist (w : List A) (x y : E) :
    dist (points g.f w x) (points g.f w y) = Trip.factor g.r w * dist x y := by
  induction w with
  | nil => exact (one_mul _).symm
  | cons a w ih =>
    change dist (g.f a (points g.f w x)) (g.f a (points g.f w y)) =
      (g.r a * Trip.factor g.r w) * _
    rw [g.similarity,ih,mul_assoc]

variable [Fintype A] [Nonempty A]

theorem contraction :
    ∃ q R : ℝ, 0 < q ∧ q < 1 ∧ 0 < R ∧ (∀ a, g.r a ≤ q) ∧
      ∀ w : List A, ‖points g.f w 0‖ ≤ R := by
  obtain ⟨a,_,h⟩ := Finset.exists_max_image Finset.univ g.r Finset.univ_nonempty
  let B := 1 + ∑ i, ‖g.b i‖
  have b : 0 < B := by unfold B; positivity
  have p := sub_pos.mpr (g.small a)
  let R := B / (1 - g.r a)
  have u : 0 < R := div_pos b p
  refine ⟨_,R,g.pos a,g.small a,u,fun i => h i (Finset.mem_univ _),?_⟩
  intro w
  induction w with
  | nil => change ‖(0 : E)‖ ≤ R; simpa using u.le
  | cons i w ih =>
    change ‖g.f i (points g.f w 0)‖ ≤ R
    rw [g.act]
    have l : ‖g.b i‖ ≤ B := (Finset.single_le_sum (f := fun j => ‖g.b j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (g.pos i).le,(g.U i).norm_map]
    apply (add_le_add l (mul_le_mul (h i (Finset.mem_univ _)) ih
      (norm_nonneg _) (g.pos a).le)).trans
    have e : R * (1 - g.r a) = B := div_mul_cancel₀ _ p.ne'
    nlinarith only [e]

end SimInput

end CutOverlaps.History.Junction
end

/-! The coding limit exists for every path, is independent of the
initial point, and is measurable in the future. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace SimInput
variable (g : SimInput A E)

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

def Y (x : Path A) := limUnder atTop (fun n => points g.f (chunk n x) 0)

omit [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] in
theorem factor_bound {q : ℝ} (u : 0 < q) (b : ∀ i, g.r i ≤ q) (w : List A) :
    Trip.factor g.r w ≤ q^w.length := by
  induction w with
  | nil => exact (pow_zero q).symm.le
  | cons a w ih =>
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (b a) ih (Trip.factor_pos g.pos _).le u.le

theorem limit_zero (x : Path A) :
    Tendsto (fun n => points g.f (chunk n x) 0) atTop (𝓝 (g.Y x)) := by
  obtain ⟨q,R,u,l,r,b,h⟩ := g.contraction
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one u.le l).mul_const R
  rw [zero_mul] at t
  have c : CauchySeq (fun n => points g.f (chunk n x) 0) := by
    refine Metric.cauchySeq_iff'.mpr fun ε e => ?_
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds e)).exists
    refine ⟨n,fun k hk => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    have a : points g.f (chunk (n+m) x) 0 =
        points g.f (chunk n x) (points g.f (chunk m (shift n x)) 0) := by
      rw [chunk_add,points,move_append]
      rfl
    rw [a,g.word_dist,dist_zero_right]
    have d := g.factor_bound u b (chunk n x)
    rw [length_chunk] at d
    exact (mul_le_mul d (h _) (norm_nonneg _) (pow_nonneg u.le _)).trans_lt hn
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete c
  rwa [Y,hy.limUnder_eq]

theorem limit (x : Path A) (z : E) :
    Tendsto (fun n => points g.f (chunk n x) z) atTop (𝓝 (g.Y x)) := by
  obtain ⟨q,R,u,l,_,b,_⟩ := g.contraction
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one u.le l).mul_const (dist z 0)
  rw [zero_mul] at t
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [(Metric.tendsto_nhds.mp (g.limit_zero x)) (ε/2) (half_pos e),
    t.eventually (gt_mem_nhds (half_pos e))] with n hn h
  refine (dist_triangle _ (points g.f (chunk n x) 0) _).trans_lt ?_
  rw [g.word_dist]
  have a := g.factor_bound u b (chunk n x)
  rw [length_chunk] at a
  exact (add_lt_add ((mul_le_mul_of_nonneg_right a dist_nonneg).trans_lt h) hn).trans_eq
    (add_halves _)

omit [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] in
theorem causal : Causal g.Y := by
  intro x y e
  have t (n) : chunk n x = chunk n y := congrArg List.ofFn
    (funext fun i => (future_at x i).symm.trans ((congrFun e i).trans (future_at y i)))
  simp only [Y,t]

theorem coded : Coded g.f g.Y := by
  intro x
  have a := (g.limit_zero x).comp (tendsto_add_atTop_nat 1)
  have c : Continuous (g.f (x 0)) := by
    simp_rw [show (g.f (x 0) : E → E) = (fun y => g.b (x 0) + g.r (x 0) • g.U (x 0) y)
      from funext (g.act _)]
    exact continuous_const.add ((g.U _).continuous.const_smul _)
  apply tendsto_nhds_unique a
  apply (c.continuousAt.tendsto.comp (g.limit_zero (shift 1 x))).congr'
  filter_upwards with n
  rw [Function.comp_apply,Function.comp_apply,WordInfo.first]
  rfl

theorem bounded : ∃ R : ℝ, 0 < R ∧ ∀ x, ‖g.Y x‖ ≤ R := by
  obtain ⟨q,R,_,_,r,_,h⟩ := g.contraction
  exact ⟨R,r,fun x => le_of_tendsto (g.limit_zero x).norm (Eventually.of_forall fun _ => h _)⟩

end SimInput

end CutOverlaps.History.Junction
end

/-! From the original Euclidean maps and the reverse cut to the
common-state conclusion or a specific strict entropy gap. No
coding, support or first-return auxiliary data are required. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace SimInput
variable (g : SimInput A E)

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]

theorem measurable : Measurable g.Y :=
  measurable_of_tendsto_metrizable (f := fun n x => points g.f (chunk n x) 0)
    (fun n => (reading A n).measurable (fun w => points g.f w 0))
    (tendsto_pi_nhds.mpr g.limit_zero)

def system : Similarities A E where
  f := g.f
  ρ := g.r
  Y := g.Y
  pos := g.pos
  small := g.small
  similarity := g.similarity
  code := g.coded
  causal := g.causal
  measurable := g.measurable

theorem invariant (V : Submodule ℝ E) :
    (∀ a, direction (g.system.f a) V = V) ↔
      ∀ a, V.map (g.U a).toLinearEquiv.toLinearMap = V := by
  change (∀ a, direction (g.f a) V = V) ↔ _
  simp only [g.rotation]

theorem reduction (p : Law A) : g.system.Conclusion p ∨ g.system.obstruction p :=
  g.system.reduction p g.bounded

theorem finite_rate (p : Law A) (V : Family p g.Y g.f)
    {B : Set (Path A)} (m : MeasurableSet B) (live : p.μ B ≠ 0) :
    Tendsto (fun n : ℕ => (g.system.scheme V).charge (ProbabilityTheory.cond p.μ B) n *
      Real.log 2 / n) atTop (𝓝 (g.system.rate V)) := by
  have t := ((g.system.scheme V).fixed_rate m live).mul_const (Real.log 2)
  apply t.congr'
  filter_upwards with n
  rw [mul_div_right_comm]

end SimInput

end CutOverlaps.History.Junction
end

/-! An exact word is a similarity between the two realized
quotient charts, even with distinct endpoint kernels. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable {s t : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem changing_kernel {f : E ≃ᵃ[ℝ] E} (inv : direction f W = V) {r : ℝ} (pos : 0 < r)
    (sim : ∀ x y, dist (f x) (f y) = r * dist x y) (x y : E) :
    dist (proj V (f x)) (proj V (f y)) = r * dist (proj W x) (proj W y) := by
  have q (x y : E) : f.linear (x-y) = f x - f y := f.toAffineMap.linearMap_vsub _ _
  have length (x : E) : ‖f.linear x‖ = r * ‖x‖ := by
    have z := q x 0
    rw [sub_zero] at z
    rw [z,←dist_eq_norm,sim,dist_zero_right]
  rw [dist_eq_norm,dist_eq_norm,←map_sub (proj V),←map_sub (proj W),←q]
  change W.map f.linear.toLinearMap = V at inv
  apply le_antisymm
  · have t : f.linear (W.starProjection (x-y)) ∈ V :=
      inv.le (Submodule.mem_map.mpr ⟨_,W.starProjection_apply_mem _,rfl⟩)
    apply (projection_le _ t).trans
    rw [←map_sub,length,proj,Submodule.starProjection_orthogonal_val]
  have t := V.starProjection_apply_mem (f.linear (x-y))
  obtain ⟨v,hv,e⟩ := Submodule.mem_map.mp (inv.ge t)
  change f.linear v = _ at e
  conv_rhs => rw [proj,Submodule.starProjection_orthogonal_val,←e,←map_sub,length]
  exact mul_le_mul_of_nonneg_left (projection_le _ hv) pos.le

omit [BorelSpace E] in
theorem directed [Countable A] (S : Similarities A E) (V : Family p S.Y S.f) {w : List A}
    (e : p.route (p.cell s) (p.cell t) w) (x y : E) :
    dist (proj (V.val s) (points S.f w x)) (proj (V.val s) (points S.f w y)) =
      Trip.factor S.ρ w * dist (proj (V.val t) x) (proj (V.val t) y) := by
  have inv : direction (Trip.product S.f w) (V.val t) = V.val s := by
    rw [Trip.product_plane]
    exact V.property.along.product e
  have scale (x y : E) : dist (Trip.product S.f w x) (Trip.product S.f w y) =
      Trip.factor S.ρ w * dist x y := by rw [Trip.product_apply,Trip.product_apply,S.multiply]
  rw [←Trip.product_apply,←Trip.product_apply]
  exact changing_kernel inv (Trip.factor_pos S.pos w) scale x y

end Similarities

end CutOverlaps.History.Junction
end

/-! Comparing meshes without a choice of coordinate chart. Two
points in one input cell determine an output cell up to the stated
ambiguity. The comparison may hold only on a set of full measure. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → E}

open Report

def adjust (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : ℝ) :=
  overhead E (2*width E) + finrank ℝ E * b

theorem compare (mf : Measurable F) (mg : Measurable G) {u t b : ℝ} (hb : 0 ≤ b)
    (i : FiniteCost μ (read mf u)) {A : Set Ω} (a : ∀ᵐ x ∂μ, x ∈ A)
    (h : ∀ x ∈ A, ∀ y ∈ A, dist (G x) (G y) ≤ Real.exp (u - t + b) * dist (F x) (F y)) :
    FiniteCost μ (read mg t) ∧
      Report.H μ (read mg t) * Real.log 2 ≤ Report.H μ (read mf u) * Real.log 2 +
        adjust E b := by
  let X := read mf u
  let P := fun k : Index E => if h : ∃ x ∈ A, X x = k then G h.choose else 0
  have e : ∀ᵐ x ∂μ, dist (G x) (P (X x)) ≤
      2*width E * Real.exp b * Real.exp (-t) := by
    filter_upwards [a] with x hx
    have live : ∃ y ∈ A, X y = X x := ⟨x,hx,rfl⟩
    rw [show P (X x) = G live.choose from dif_pos live]
    obtain ⟨hy,he⟩ := live.choose_spec
    have c : dist (F x) (F live.choose) ≤ 2 * width E * Real.exp (-u) := by
      apply (dist_triangle _ (center u (X x)) _).trans
      rw [two_mul,add_mul,dist_comm (center _ _) _]
      have ec : dist (F live.choose) (center u (X live.choose)) ≤ width E * Real.exp (-u) :=
        close _ _
      rw [he] at ec
      exact add_le_add (close _ _) ec
    refine (h x hx _ hy).trans ((mul_le_mul_of_nonneg_left c (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_left_comm,←Real.exp_add,mul_assoc (2*width E) (Real.exp b),←Real.exp_add,
      show u - t + b + -u = b + -t by ring]
  obtain ⟨j,z⟩ := predicted mg (mul_nonneg zero_le_two (width_pos E).le)
    i P (fun _ => b) (fun _ => hb) (integrable_const _) e
  rw [integral_const,probReal_univ,one_smul] at z
  exact ⟨j,z⟩

theorem change_grid (mf : Measurable F) (mg : Measurable G) (u t : ℝ)
    (i : FiniteCost μ (read mf u)) {A : Set Ω} (a : ∀ᵐ x ∂μ, x ∈ A)
    {r : ℝ} (p : 0 < r)
    (h : ∀ x ∈ A, ∀ y ∈ A, dist (G x) (G y) = r * dist (F x) (F y)) :
    FiniteCost μ (read mg t) ∧
      |Report.H μ (read mg t) * Real.log 2 - Report.H μ (read mf u) * Real.log 2| ≤
        adjust E |t-u+Real.log r| := by
  let b := |t-u+Real.log r|
  have e : r ≤ Real.exp (u - t + b) := by
    rw [← Real.log_le_log_iff p (Real.exp_pos _),Real.log_exp]
    linarith only [show t-u+Real.log r ≤ b from le_abs_self _]
  have f : r⁻¹ ≤ Real.exp (t - u + b) := by
    rw [← Real.log_le_log_iff (inv_pos.mpr p) (Real.exp_pos _),Real.log_exp,Real.log_inv]
    linarith only [show -(t-u+Real.log r) ≤ b from neg_le_abs _]
  have c := compare mf mg (abs_nonneg _) i a (fun x hx y hy =>
    (h x hx y hy).trans_le (mul_le_mul_of_nonneg_right e dist_nonneg))
  have d := compare mg mf (abs_nonneg _) c.1 a (fun x hx y hy => by
    rw [h x hx y hy]
    exact (inv_mul_cancel_left₀ p.ne' _).symm.le.trans (mul_le_mul_of_nonneg_right f
      (mul_nonneg p.le dist_nonneg)))
  exact ⟨c.1,abs_le.mpr ⟨by linarith only [d.2],by linarith only [c.2]⟩⟩

end Mesh

end CutOverlaps.History.Junction
end

/-! Identifying the entropy under the actual regular conditional
laws with the integrated conditional surprise. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → X} {V : Ω → Y}

namespace Conditional
variable (K : Conditional μ U) (L : Conditional μ V)
variable [Countable I] (R : Report Ω I) [IsProbabilityMeasure μ]

theorem integrated (c : Report.FiniteCost μ R) :
    K.entropy R = ∫ z, Report.H (K.row z) R ∂μ := by
  have h := (Report.kernel_mean K.invariant (K.cost R c).1).2.2
  rw [entropy,←h]
  apply integral_congr_ae
  filter_upwards [K.fibre] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [surprise,probability,K.fixed hx]
  rfl

variable [MeasurableSpace X] [Nonempty Ω] [StandardBorelSpace Ω] [MeasurableEq X]

theorem posterior_h (m : Measurable U) (c : Report.FiniteCost μ R) :
    (given μ m).entropy R = ∫ z, Report.H (Slice.posterior μ U z) R ∂μ.map U := by
  rw [(given μ m).integrated R c,integral_map m.aemeasurable
    (Report.entropy_measurable _ _).aestronglyMeasurable]
  rfl

end Conditional

end CutOverlaps.History.Junction
end

/-! Conditional mutual information of a word and a projected point,
including the finite-n equality given the entire raw past. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

open MetricFactor

theorem past_block (n : ℕ) :
    (∫ z, Report.H (p.fresh z) (reading A n) ∂p.pasts) * Real.log 2 = n * S.hn p := by
  letI := upgradeStandardBorel (Stream A)
  let K := Conditional.given p.μ past_m
  have e := K.update (rows p (zero S)) (a := fun _ => ())
    (fun _ => by simp) (fun _ _ => by simp [signal])
  have a : (∫ z, Report.H (p.fresh z) (reading A n) ∂p.pasts) =
      (rows p (zero S)).entropy (reading A n) := by
    rw [Law.pasts,Law.fresh,←Conditional.posterior_h (reading A n) past_m
      (WordInfo.finite d.paid n),K.integrated _ (WordInfo.finite d.paid n),
      Conditional.integrated _ _ (WordInfo.finite d.paid n)]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [show K.row x = (rows p (zero S)).row x from by simpa using hx]
  rw [a,block_entropy _ d.paid,hn,mul_assoc]

theorem past_quotient (v : S.stable p V) (n : ℕ) :
    (∫ z, Report.H (Slice.posterior p.μ (signal (S.project V)) z) (reading A n)
      ∂p.μ.map (signal (S.project V))) * Real.log 2 = n * S.hV p V := by
  have a := Similarities.projected d.bounded v.2
  rw [←Conditional.posterior_h _ (signal_m a.measurable) (WordInfo.finite d.paid n)]
  change (rows p a).entropy (reading A n) * Real.log 2 = _
  rw [block_entropy _ d.paid,mul_assoc]
  rfl

theorem conditional_mutual (v : S.stable p V) (n : ℕ) :
    ((∫ z, Report.H (p.fresh z) (reading A n) ∂p.pasts) -
      (∫ z, Report.H (Slice.posterior p.μ (signal (S.project V)) z) (reading A n)
        ∂p.μ.map (signal (S.project V)))) * Real.log 2 =
      n * (Trip.chi p S.ρ * S.D p V) := by
  rw [sub_mul,d.past_block n,d.past_quotient v n,D,
    mul_div_cancel₀ _ d.positive_chi.ne',mul_sub]

end IntegrableWords

end CutOverlaps.History.Junction
end
