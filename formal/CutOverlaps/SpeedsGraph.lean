import CutOverlaps.ComparisonExponential

/-! Taking powers at a common clock recovers both halves of a graph exponential, even after the extraction of a subsequence. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {r : ℕ → ℝ} {t : ℝ}

def ticks (t r : ℝ) := ⌊t/r⌋₊

theorem clock_le {u : ℝ} (pr : 0 < u) (pt : 0 < t) : (ticks t u : ℝ) * u ≤ t :=
  (le_div_iff₀ pr).mp (Nat.floor_le (div_pos pt pr).le)

theorem clock_limit (pr : ∀ i, 0 < r i) (r0 : Tendsto r atTop (𝓝 0)) (pt : 0 < t) :
    Tendsto (fun i => (ticks t (r i) : ℝ) * r i) atTop (𝓝 t) := by
  have h := tendsto_const_nhds (x:=t) (f:=(atTop : Filter ℕ)) |>.sub r0
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun i => ?_) (fun i => clock_le (pr i) pt)
  have k := (div_lt_iff₀ (pr i)).mp (Nat.lt_floor_add_one (t / r i))
  change t - r i ≤ ↑⌊t / r i⌋₊ * r i
  linarith

theorem steps_exp (x : B) (r : ℝ) (n : ℕ) :
    (exp (r • x))^n = exp (((n:ℝ) * r) • x) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ B
  rw [←exp_nsmul,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]

theorem approach_power (pr : ∀ i, 0 < r i) (r0 : Tendsto r atTop (𝓝 0)) (pt : 0 < t)
    (x : B) {u : ℕ → B} (h : ∀ i, ‖u i‖ ≤ 1)
    (d : Tendsto (fun i => (r i)⁻¹ • (u i - 1)) atTop (𝓝 x)) :
    Tendsto (fun i => (u i)^(ticks t (r i))) atTop (𝓝 (exp (t • x))) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ B
  have a := clock_limit pr r0 pt
  have small := (d.sub (exponential_direction x pr r0)).norm
  rw [sub_self,norm_zero] at small
  have c : Continuous (fun t : ℝ => exp (t • x)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨C,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=t)).exists_bound_of_continuousOn c.continuousOn
  have lim := (a.mul small).mul_const C
  rw [mul_zero,zero_mul] at lim
  have back := (c.tendsto t).comp a
  suffices Tendsto (fun i => (u i)^(ticks t (r i)) -
      exp ((((ticks t (r i)):ℝ) * r i) • x)) atTop (𝓝 0) by
    simpa only [Function.comp_def, sub_add_cancel,zero_add] using this.add back
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) lim
  have bound (j : ℕ) (hj : j ≤ ticks t (r i)) : ‖exp (r i • x)^j‖ ≤ C := by
    rw [steps_exp]
    exact b _ ⟨mul_nonneg (Nat.cast_nonneg j) (pr i).le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (pr i).le).trans (clock_le (pr i) pt)⟩
  have cmp := telescope (h i) (ticks t (r i)) bound
  rw [steps_exp] at cmp
  simp only [←smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (pr i)).le]
  rw [←mul_assoc, mul_assoc _ (r i),mul_inv_cancel₀ (pr i).ne',mul_one]
  exact cmp

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The tangent space of the graph of a homomorphism uses common scales. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem idle (r : ℕ → ℝ) : Approach r (fun _ => (1 : Turn K)) 0 := by
  refine ⟨tendsto_const_nhds, tendsto_const_nhds.congr fun i => ?_⟩
  change (0 : Endo K) = (r i)⁻¹ • ((1:Endo K)-1)
  rw [sub_self,smul_zero]

theorem dilate {t : ℝ} (pt : 0 < t) {u : ℕ → Turn K}
    (h : Approach (fun i => t * r i) u X) : Approach r u (t • X) := by
  refine ⟨h.base,((tendsto_const_nhds (x:=t)).smul h.dir).congr ?_⟩
  intro i
  change t • Speed.slope (t * r i) _ = Speed.slope (r i) _
  rw [Speed.slope,Speed.slope,smul_smul,mul_inv,←mul_assoc,mul_inv_cancel₀ pt.ne',one_mul]

def Twin (ρ : G →* Turn J) (p : Endo K × Endo J) :=
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ∃ u : ℕ → G, Approach a (fun i => (u i).val) p.1 ∧ Approach a (fun i => ρ (u i)) p.2

theorem still (ρ : G →* Turn J) : Twin ρ 0 := by
  intro a _ _
  refine ⟨fun _ => 1,idle a,?_⟩
  simpa only [map_one] using (idle (K:=J) a)

variable {p q : Endo K × Endo J}

theorem Twin.sum (h : Twin ρ p) (k : Twin ρ q) : Twin ρ (p+q) := by
  intro a pos small
  obtain ⟨u,b,c⟩ := h a pos small
  obtain ⟨v,d,e⟩ := k a pos small
  refine ⟨fun i => u i * v i,b.mul d,?_⟩
  simp only [map_mul]
  exact c.mul e

theorem Twin.opposite (h : Twin ρ p) : Twin ρ (-p) := by
  intro a pos small
  obtain ⟨u,b,c⟩ := h a pos small
  refine ⟨fun i => (u i)⁻¹,b.inverse,?_⟩
  simp only [map_inv]
  exact c.inverse

theorem Twin.scale (h : Twin ρ p) {t : ℝ} (pt : 0 < t) : Twin ρ (t • p) := by
  intro a pos small
  have shrink : Tendsto (fun j => t * a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using small.const_mul t
  obtain ⟨u,b,c⟩ := h _ (fun i => mul_pos pt (pos i)) shrink
  exact ⟨u,dilate pt b,dilate pt c⟩

def graph (ρ : G →* Turn J) : Submodule ℝ (Endo K × Endo J) where
  carrier := {p | Twin ρ p}
  zero_mem' := still ρ
  add_mem' := fun a b => Twin.sum a b
  smul_mem' := by
    intro t p h
    change Twin ρ p at h
    change Twin ρ (t • p)
    rcases lt_trichotomy t 0 with neg|eq|pos
    · have id : -((-t) • p) = t • p := (congrArg Neg.neg (neg_smul t p)).trans (neg_neg _)
      exact (congrArg (Twin ρ) id).mp (h.scale (neg_pos.mpr neg)).opposite
    · subst t
      exact (congrArg (Twin ρ) (zero_smul ℝ p)).mpr (still ρ)
    exact h.scale pos

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The larger of the time step and the image step supplies a normalization in a compact set. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem normalized (v : Turn J) {q : ℝ} (p : 0 < q) :
    max (q / max q (Rotor.step v)) ‖Speed.slope (max q (Rotor.step v)) v‖ = 1 := by
  let s := max q (Rotor.step v)
  have ps : 0 < s := lt_max_of_lt_left p
  have e : ‖Speed.slope s v‖ = Rotor.step v / s := by
    change ‖s⁻¹ • (Rotor.matrix v - (1:Endo J))‖ = dist (Rotor.matrix v) (1 : Endo J) / s
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ps).le,dist_eq_norm,div_eq_mul_inv,mul_comm]
  change max (q/s) ‖Speed.slope s v‖ = 1
  rw [e,max_div_div_right ps.le]
  exact div_self ps.ne'

theorem compact_pairs {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (a : ℕ → ℝ) (b : ℕ → E) (p : ∀ i, 0 ≤ a i)
    (e : ∀ i, max (a i) ‖b i‖ = 1) :
    ∃ c : ℝ, ∃ y : E, ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun i => a (f i)) atTop (𝓝 c) ∧
      Tendsto (fun i => b (f i)) atTop (𝓝 y) ∧
      max c ‖y‖ = 1 := by
  let z := fun i => (a i, b i)
  have bound (i : ℕ) : z i ∈ Metric.closedBall (0 : ℝ × E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    dsimp only [z]
    rw [Real.norm_of_nonneg (p i),e]
  obtain ⟨⟨c,y⟩,_,f,inc,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have ha : Tendsto (fun i => a (f i)) atTop (𝓝 c) := (continuous_fst.tendsto _).comp lim
  have hb : Tendsto (fun i => b (f i)) atTop (𝓝 y) := (continuous_snd.tendsto _).comp lim
  refine ⟨c,y,f,inc,ha,hb,?_⟩
  have hc := ha.max hb.norm
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr (fun i => (e (f i)).symm))

theorem compact_slopes (pr : ∀ i, 0 < r i) (v : ℕ → Turn J)
    (s : ℕ → ℝ) (eq : ∀ i, s i = max (r i) (Rotor.step (v i))) :
    ∃ c : ℝ, ∃ Y : Endo J, ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun i => r (f i) / s (f i)) atTop (𝓝 c) ∧
      Tendsto (fun i => Speed.slope (s (f i)) (v (f i))) atTop (𝓝 Y) ∧
      max c ‖Y‖ = 1 := by
  refine compact_pairs (fun i => r i / s i) (fun i => Speed.slope (s i) (v i)) ?_ ?_
  · intro i
    exact div_nonneg (pr i).le (by rw [eq]; exact le_max_of_le_left (pr i).le)
  · intro i
    dsimp only
    rw [eq]
    exact normalized (v i) (pr i)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Taking the difference of two conjugates gives the bracket simultaneously in both factors. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem first_mem (h : (X,Y) ∈ graph ρ) : X ∈ Gauge.tangent G := by
  intro r p l
  obtain ⟨u,a,_⟩ := h r p l
  exact ⟨u,a⟩

theorem second_mem (h : (X,Y) ∈ graph ρ) : Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J)) := by
  intro r p l
  obtain ⟨u,_,b⟩ := h r p l
  exact ⟨fun i => ⟨ρ (u i),Subgroup.mem_top _⟩,b⟩

theorem turning (h : (X,Y) ∈ graph ρ) (g : G) :
    (rotate g.val X, rotate (ρ g) Y) ∈ graph ρ := by
  intro r p l
  obtain ⟨u,a,b⟩ := h r p l
  refine ⟨fun i => g * u i * g⁻¹,a.conjugate g.val,?_⟩
  simp only [map_mul,map_inv]
  exact b.conjugate _

theorem derivative {v : ℕ → Turn K} (a : Approach r v X) (Z : Endo K) :
    Tendsto (fun i => (r i)⁻¹ • (rotate (v i) Z - Z)) atTop (𝓝 (X*Z-Z*X)) := by
  have p := tendsto_const_nhds (x:=Z) (f:=atTop (α:=ℕ))
  have l := ((a.dir.mul p).mul a.inverse.mat).add (p.mul a.inverse.dir)
  have neg : Z * -X = -(Z * X) := DFunLike.ext _ _ fun v => map_neg Z (X v)
  rw [mul_one,neg,←sub_eq_add_neg] at l
  exact l.congr fun i => (scale_difference _ _ _).symm

theorem bracket (h : (X,Y) ∈ graph ρ) (k : (Z,T) ∈ graph ρ) :
    (X*Z-Z*X, Y*T-T*Y) ∈ graph ρ := by
  obtain ⟨u,a,b⟩ := h Infinitesimal.slice slice_pos tendsto_one_div_add_atTop_nhds_zero_nat
  apply (graph ρ).closed_of_finiteDimensional.mem_of_tendsto
    ((derivative a Z).prodMk_nhds (derivative b T))
  filter_upwards with i
  have m := (graph ρ).smul_mem (Infinitesimal.slice i)⁻¹ ((graph ρ).sub_mem (turning k (u i)) k)
  simp only [Prod.mk_sub_mk,Prod.smul_mk] at m
  exact m

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! A single pair of limiting directions determines all common one-parameter motions. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem common_motion [CompactSpace G] (cont : Continuous ρ)
    {u : ℕ → G} (pr : ∀ i, 0 < r i) (r0 : Tendsto r atTop (𝓝 0))
    (a : Approach r (fun i => (u i).val) X) (b : Approach r (fun i => ρ (u i)) Y)
    {t : ℝ} (pt : 0 < t) :
    ∃ g : G, Rotor.matrix g.val = exp (t • X) ∧ Rotor.matrix (ρ g) = exp (t • Y) := by
  let f : G → Endo K × Endo J := fun g => (Rotor.matrix g.val, Rotor.matrix (ρ g))
  have cf : Continuous f := ((matrix_isometry (K:=K)).continuous.comp continuous_subtype_val).prodMk
    ((matrix_isometry (K:=J)).continuous.comp cont)
  have c := approach_power pr r0 pt X (u:=fun i => Rotor.matrix (u i).val)
    (fun i => matrix_norm _) a.dir
  have d := approach_power pr r0 pt Y (u:=fun i => Rotor.matrix (ρ (u i)))
    (fun i => matrix_norm _) b.dir
  have mem : (exp (t • X),exp (t • Y)) ∈ Set.range f := by
    apply (isCompact_range cf).isClosed.mem_of_tendsto (c.prodMk_nhds d)
    filter_upwards with n
    refine ⟨(u n) ^ ticks t (r n),Prod.ext (matrix_power _ _) ?_⟩
    change Rotor.matrix (ρ (_ ^ _)) = _
    rw [map_pow,matrix_power]
  obtain ⟨g,hg⟩ := mem
  exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩

theorem flows [CompactSpace G] (cont : Continuous ρ) (h : (X,Y) ∈ graph ρ)
    {t : ℝ} (pt : 0 < t) :
    ∃ g : G, Rotor.matrix g.val = exp (t • X) ∧ Rotor.matrix (ρ g) = exp (t • Y) := by
  obtain ⟨u,a,b⟩ := h Infinitesimal.slice slice_pos tendsto_one_div_add_atTop_nhds_zero_nat
  exact common_motion cont slice_pos tendsto_one_div_add_atTop_nhds_zero_nat a b pt

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Reparametrizing a common motion proves membership. A vertical tangent vector would contradict uniqueness of the motion over the identity. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem exp_approach {v : ℕ → Turn K} (pr : ∀ i, 0 < r i) (r0 : Tendsto r atTop (𝓝 0))
    (e : ∀ i, Rotor.matrix (v i) = exp (r i • X)) : Approach r v X := by
  constructor
  · have c : Continuous (fun t : ℝ => exp (t • X)) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const X t).continuousAt
    have a : Tendsto (fun i => Rotor.matrix (v i)) atTop (𝓝 (1:Endo K)) := by
      have b := (c.tendsto 0).comp r0
      rw [show (0:ℝ) • X = 0 from zero_smul ℝ X,exp_zero] at b
      exact b.congr (fun i => (e i).symm)
    have e' := tendsto_iff_dist_tendsto_zero.mp a
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact e'
  · refine (exponential_direction X pr r0).congr ?_
    intro i
    change _ = Speed.slope (r i) (v i)
    rw [Speed.slope,e i]

theorem from_pair [CompactSpace G] (cont : Continuous ρ)
    {u : ℕ → G} (pr : ∀ i, 0 < r i) (r0 : Tendsto r atTop (𝓝 0))
    (a : Approach r (fun i => (u i).val) X) (b : Approach r (fun i => ρ (u i)) Y) :
    (X,Y) ∈ graph ρ := by
  intro s p l
  choose v h k using fun i => common_motion cont pr r0 a b (p i)
  exact ⟨v,exp_approach p l h,exp_approach p l k⟩

theorem no_vertical [CompactSpace G] (cont : Continuous ρ)
    (h : (0,Y) ∈ graph ρ) : Y = 0 := by
  have e (i : ℕ) : Rotor.matrix (1:Turn J) = exp (Infinitesimal.slice i • Y) := by
    obtain ⟨g,a,b⟩ := flows cont h (slice_pos i)
    rw [show Infinitesimal.slice i • (0:Endo K) = 0 by ext x; simp,exp_zero] at a
    have eq : g = 1 := Subtype.ext ((matrix_isometry (K:=K)).injective a)
    rwa [eq,map_one] at b
  have k := exp_approach (v:=fun _ => (1:Turn J)) slice_pos
    tendsto_one_div_add_atTop_nhds_zero_nat e
  exact tendsto_nhds_unique k.dir (idle _).dir

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Renormalizing a source motion gives a nonzero tangent pair. Vertical uniqueness forces a nonzero time ratio and hence a genuine lift. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem renormalize {v : ℕ → Turn K} {s : ℕ → ℝ} {f : ℕ → ℕ} {c : ℝ}
    (pr : ∀ i, 0 < r i) (a : Approach r v X) (inc : StrictMono f)
    (l : Tendsto (fun i => r (f i) / s (f i)) atTop (𝓝 c)) :
    Approach (s ∘ f) (v ∘ f) (c • X) := by
  refine ⟨a.base.comp inc.tendsto_atTop,(l.smul (a.dir.comp inc.tendsto_atTop)).congr ?_⟩
  intro i
  change (r (f i) / s (f i)) • Speed.slope (r (f i)) (v (f i)) =
    Speed.slope (s (f i)) (v (f i))
  rw [Speed.slope,Speed.slope,smul_smul,div_eq_inv_mul,mul_assoc,
    mul_inv_cancel₀ (pr _).ne',mul_one]

theorem lift_pair [CompactSpace G] (cont : Continuous ρ)
    {u : ℕ → G} (pr : ∀ i, 0 < r i) (r0 : Tendsto r atTop (𝓝 0))
    (a : Approach r (fun i => (u i).val) X) :
    ∃ c : ℝ, ∃ Y : Endo J, (c • X,Y) ∈ graph ρ ∧ max c ‖Y‖ = 1 := by
  let v := fun i => ρ (u i)
  let s := fun i => max (r i) (Rotor.step (v i))
  have ps (i : ℕ) : 0 < s i := lt_max_of_lt_left (pr i)
  have b : Tendsto v atTop (𝓝 1) := by
    have k : Tendsto u atTop (𝓝 (1:G)) := tendsto_subtype_rng.mpr a.base
    have l := (cont.tendsto 1).comp k
    rw [map_one] at l
    exact l
  have s0 : Tendsto s atTop (𝓝 0) := by
    have l := r0.max (tendsto_iff_dist_tendsto_zero.mp b)
    rw [max_self] at l
    exact l
  obtain ⟨c,Y,f,inc,cl,yl,e⟩ := compact_slopes pr v s (fun _ => rfl)
  refine ⟨c,Y,?_,e⟩
  exact from_pair cont (u:=u ∘ f) (fun i => ps (f i)) (s0.comp inc.tendsto_atTop)
    (renormalize pr a inc cl) ⟨b.comp inc.tendsto_atTop,yl⟩

theorem lift [CompactSpace G] (cont : Continuous ρ) (h : X ∈ Gauge.tangent G) :
    ∃ Y, (X,Y) ∈ graph ρ := by
  obtain ⟨u,a⟩ := h Infinitesimal.slice slice_pos tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c,Y,m,unit⟩ := lift_pair cont (u:=u) slice_pos
    tendsto_one_div_add_atTop_nhds_zero_nat a
  have nz : c ≠ 0 := by
    intro eq
    have z : c • X = 0 := by rw [eq]; exact zero_smul ℝ X
    rw [z] at m
    rw [eq,no_vertical cont m,norm_zero,max_self] at unit
    exact zero_ne_one unit
  have k := (graph ρ).smul_mem c⁻¹ m
  rw [Prod.smul_mk, show c⁻¹ • c • X = X from inv_smul_smul₀ nz X] at k
  exact ⟨_,k⟩

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Vertical uniqueness extends the derivative to a linear map on ambient matrices. Nothing is required of that extension away from the source Lie algebra. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem extend_graph {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (U : Submodule ℝ (E × F))
    (h : ∀ y : F, (0,y) ∈ U → y = 0) :
    ∃ L : E →ₗ[ℝ] F, ∀ x y, (x,y) ∈ U → L x = y := by
  let A := (LinearMap.fst ℝ E F).comp U.subtype
  have a : LinearMap.ker A = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨⟨x,y⟩,m⟩ hx
    change x = 0 at hx
    subst x
    exact Subtype.ext (Prod.ext rfl (h y m))
  obtain ⟨B,inv⟩ := A.exists_leftInverse_of_injective a
  let P := (LinearMap.snd ℝ E F).comp U.subtype
  refine ⟨P.comp B,fun x y k => ?_⟩
  have eq := LinearMap.congr_fun inv (⟨(x,y),k⟩ : U)
  exact congrArg P eq

theorem extension [CompactSpace G] (cont : Continuous ρ) :
    ∃ L : Endo K →ₗ[ℝ] Endo J, ∀ x y, (x,y) ∈ graph ρ → L x = y :=
  extend_graph (graph ρ) (fun _ h => no_vertical cont h)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end
