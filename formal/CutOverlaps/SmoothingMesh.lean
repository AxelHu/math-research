import CutOverlaps.SmoothingContraction
import CutOverlaps.SmoothingPolynomials

/-! Measurable finite approximations; the atomic expectation is an actual product integral. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u v
variable {I : Type v} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {δ : ℝ} {k : ℕ}

theorem mesh (Γ : Type u) [MetricSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [CompactSpace Γ] [Nonempty Γ] (pos : 0 < δ) :
    ∃ s : Set Γ, s.Finite ∧ ∃ ρ : Γ → s, Measurable ρ ∧ ∀ x : Γ, dist x (ρ x : Γ) < δ := by
  obtain ⟨s,_,hs,cov⟩ := (isCompact_univ : IsCompact (univ : Set Γ)).finite_cover_balls pos
  have near (x : Γ) : ∃ y : s, dist x y < δ := by
    obtain ⟨y,mem⟩ := mem_iUnion.mp (cov (mem_univ x))
    obtain ⟨hy,close⟩ := mem_iUnion.mp mem
    exact ⟨⟨y,hy⟩,close⟩
  haveI : Nonempty s := (near (Classical.arbitrary Γ)).nonempty
  letI := hs.fintype
  obtain ⟨e,onto⟩ := exists_surjective_nat s
  let P := fun (j : ℕ) (x : Γ) => dist x (e j) < δ
  have hit (x : Γ) : ∃ j, P j x := by
    obtain ⟨y,hy⟩ := near x
    obtain ⟨j,rfl⟩ := onto y
    exact ⟨j,hy⟩
  exact ⟨s,hs,fun x => e (Nat.find (hit x)),
    Measurable.find (f:=fun j _ => e j) (p:=P) (fun _ => measurable_const)
      (fun _ => measurableSet_ball) hit, fun x => Nat.find_spec (hit x)⟩

variable {X : Type u} [MeasurableSpace X] {ρ : X → I}

def masses (ρ : X → I) (ν : Measure X) (i : I) : ℝ := (ν.map ρ).real {i}

theorem integrate (hρ : Measurable ρ) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : I → ℝ) :
    Offer.mean (masses ρ ν) F = ∫ x, F (ρ x) ∂ν := by
  rw [← integral_map hρ.aemeasurable (measurable_of_finite F).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [Offer.mean,masses,smul_eq_mul]

theorem law (hρ : Measurable ρ) (ν : Measure X) [IsProbabilityMeasure ν] :
    Offer.law (masses ρ ν) := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  simpa [Offer.mean] using integrate hρ ν (fun _ => 1)

theorem integrate_pi (hρ : Measurable ρ) (ν : Fin k → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (F : (Fin k → I) → ℝ) :
    Offer.mean (Offer.product (fun i => masses ρ (ν i))) F =
      ∫ x, F (fun i => ρ (x i)) ∂Measure.pi ν := by
  let Q := fun x : Fin k → X => fun i => ρ (x i)
  have meas : Measurable Q := measurable_pi_lambda _ fun i => hρ.comp (measurable_pi_apply i)
  rw [← integrate meas (Measure.pi ν) F]
  have joint : (Measure.pi ν).map Q = Measure.pi (fun i => (ν i).map ρ) :=
    Measure.pi_map_pi (f:=fun _ => ρ) (fun _ => hρ.aemeasurable)
  congr 1
  funext w
  simp only [Offer.product,masses,Measure.real,joint,Measure.pi_singleton,ENNReal.toReal_prod]

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Right multiplication by an independent kernel sample on a left coset. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {D s N m n k : ℕ} {R M C η : ℝ}

variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

def translate (μ : Measure G) (c : Turn K) : Measure (Turn K) :=
  μ.map (fun g : G => c*g.val)

def smoothed (ζ : Glow.Kernel G μ D s) (N : ℕ) (ν : Measure (Turn K)) (y : Turn K) :=
  ∫ x, ζ.density N (x⁻¹ * y) ∂ν

def noise (ζ : Glow.Kernel G μ D s) (N : ℕ) (ν : Measure (Turn K)) : Measure (Turn K) :=
  (ν.prod (μ.withDensity (fun g : G => ENNReal.ofReal (ζ.density N g.val)))).map
    (fun p : Turn K × G => p.1 * p.2.val)

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Scale-independent normalization of the double cone by a Haar ball. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {Γ : Type u} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Cone.Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r R M C δ η : ℝ} {D n k : ℕ}

open Cone

def Lower (μ : Measure Γ) (D : ℕ) (c : ℝ) :=
  ∀ r ∈ Ioc (0:ℝ) 1, c*r^D ≤ μ.real (ball 1 r)

def Wide (ν : Measure Γ) (R M : ℝ) (D : ℕ) :=
  ∀ x : Γ, ν.real (ball x (1/R)) ≤ M/R^D

omit [Cone.Bi Γ] [IsTopologicalGroup Γ] [μ.IsHaarMeasure] in
theorem funded (lower : Lower μ D C) (big : 1 ≤ R) :
    C * (1/(16*R))^D * (1/2) ≤ weight μ (1/(8*R)) := by
  have pos : 0 < R := by linarith
  let r := 1/(16*R)
  have small : r ∈ Ioc (0:ℝ) 1 := by
    refine ⟨by unfold r; positivity,?_⟩
    unfold r
    exact (div_le_one (by positivity)).mpr (by linarith)
  have f : r = 1/(8*R)/2 := by unfold r; ring
  calc
    _ ≤ μ.real (ball 1 r) * (1/2) :=
      mul_le_mul_of_nonneg_right (lower _ small) (by norm_num)
    _ = ∫ x, (ball 1 r).indicator (fun _ : Γ => (1/2:ℝ)) x ∂μ := by
      rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul]
    _ ≤ weight μ (1/(8*R)) := by
      refine integral_mono ((integrable_const _).indicator measurableSet_ball)
        (integ μ (bump_cont _ _)) ?_
      intro x
      by_cases hx : x ∈ ball (1:Γ) r
      · rw [indicator_of_mem hx]
        apply bump_high (by positivity)
        rw [dist_comm,← f]
        exact (mem_ball.mp hx).le
      · rw [indicator_of_notMem hx]
        exact bump_nn _ _ _

theorem height (pos : 0 < r) (x y : Γ) : double μ r x y ≤ 1/weight μ r := by
  calc
    _ ≤ ∫ z, cone μ r x z * (1/weight μ r) ∂μ := by
      refine integral_mono (integ μ ((cone_cont μ _ _).mul (cone_cont μ _ _)))
        (integ μ ((cone_cont μ _ _).mul continuous_const)) ?_
      intro z
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (bump_le pos _ _) (weight_pos μ _).le)
        (cone_nn μ _ _ _)
    _ = _ := by rw [integral_mul_const,(cone_density μ r x).mean,one_mul]

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Independence survives conditioning on a tuple of positive-mass labels, including finite subprobabilities. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

open ProbabilityTheory

universe u v
variable {J : Type u} [Fintype J] {X : J → Type v} [∀ i, MeasurableSpace (X i)]
    {ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (ν i)]
    {E : ∀ i, Set (X i)}

theorem coordinate_mass (positive : Measure.pi ν (univ.pi E) ≠ 0) (i : J) :
    ν i (E i) ≠ 0 := by
  rw [Measure.pi_pi] at positive
  exact Finset.prod_ne_zero_iff.mp positive i (Finset.mem_univ i)

theorem condition_pi (positive : Measure.pi ν (univ.pi E) ≠ 0) :
    cond (Measure.pi ν) (univ.pi E) = Measure.pi (fun i => cond (ν i) (E i)) := by
  haveI prob (i) := cond_isProbabilityMeasure (coordinate_mass positive i)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [cond_apply' (MeasurableSet.univ_pi hs), ← pi_inter_distrib,Measure.pi_pi,Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun i _ _ _ _ => Or.inl (coordinate_mass positive i)),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (cond_apply' (hs i) (ν i)).symm

theorem condition_image {Y : Type*} [MeasurableSpace Y]
    (positive : Measure.pi ν (univ.pi E) ≠ 0) (f : ∀ i, X i → Y) (meas : ∀ i, Measurable (f i)) :
    (cond (Measure.pi ν) (univ.pi E)).map (fun x i => f i (x i)) =
      Measure.pi (fun i => (cond (ν i) (E i)).map (f i)) := by
  haveI prob (i) := cond_isProbabilityMeasure (coordinate_mass positive i)
  rw [condition_pi positive]
  exact Measure.pi_map_pi (fun i => (meas i).aemeasurable)

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Recover arbitrary continuous tests of an independent product from common fine finite meshes. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X]
    {k : ℕ} {δ b η : ℝ}

theorem close_test (pos : 0 < δ) (ν : Fin k → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] {F : (Fin k → X) → ℝ} (cf : Continuous F)
    (finite : ∀ (s : Set X) [Fintype s] (ρ : X → s), Measurable ρ →
      (∀ x : X, dist x (ρ x : X) < δ) →
      |Offer.mean (Offer.product (fun i => masses ρ (ν i)))
        (fun w => F (fun i => (w i : X))) - b| ≤ η) :
    |(∫ x, F x ∂Measure.pi ν) - b| ≤ η := by
  apply le_of_forall_pos_le_add
  intro ε pe
  obtain ⟨r,pr,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) ε pe
  obtain ⟨s,fs,ρ,meas,near⟩ := mesh X (lt_min pos pr)
  letI := fs.fintype
  let Q := fun x : Fin k → X => fun i => ρ (x i)
  let H := fun w : Fin k → s => F (fun i => (w i : X))
  have mq : Measurable Q := measurable_pi_lambda _ fun i => meas.comp (measurable_pi_apply i)
  have ih : Integrable (fun x => H (Q x)) (Measure.pi ν) :=
    Integrable.comp_measurable (g:=H) (f:=Q) Integrable.of_finite mq
  have bound := finite s ρ meas (fun x => (lt_min_iff.mp (near x)).1)
  change |Offer.mean _ H - b| ≤ η at bound
  rw [integrate_pi meas ν H] at bound
  refine (abs_sub_le _ (∫ x, H (Q x) ∂Measure.pi ν) _).trans ?_
  rw [add_comm η]
  apply add_le_add _ bound
  rw [← integral_sub (integ _ cf) ih,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=ε) ?_).trans_eq (by rw [probReal_univ,mul_one])
  refine Eventually.of_forall fun x => ?_
  rw [← dist_eq_norm]
  exact (small (a:=x) (b:=fun i => (ρ (x i) : X))
    ((dist_pi_lt_iff pr).mpr (fun i => (lt_min_iff.mp (near (x i))).2))).le

theorem continuous_ordered {Γ : Type*} [Monoid Γ] [TopologicalSpace Γ] [ContinuousMul Γ] :
    Continuous (fun x : Fin k → Γ => (List.ofFn x).prod) := by
  induction k with
  | zero => simpa only [List.ofFn_zero,List.prod_nil] using
      (continuous_const : Continuous (fun _ : Fin 0 → Γ => (1:Γ)))
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi fun i => continuous_apply i.succ))

theorem continuous_of_test {Γ : Type*} [MetricSpace Γ] {c : ℝ} (pos : 0 ≤ c)
    {F : Γ → ℝ} (lip : ∀ x y, |F x-F y| ≤ c * dist x y) : Continuous F := by
  apply LipschitzWith.continuous (K:=⟨c,pos⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact lip x y

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! The right noise is a probability. Its convolution has a measurable nonnegative representative. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] {μ : Measure G}
    {D s N : ℕ} (ζ : Glow.Kernel G μ D s)
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem kernel_prob [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] (hN : 0 < N) :
    IsProbabilityMeasure (μ.withDensity (fun g : G => ENNReal.ofReal (ζ.density N g.val))) := by
  have integrable : Integrable (fun g : G => ζ.density N g.val) μ :=
    ((ζ.continuous hN).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable (Eventually.of_forall fun _ => ζ.nonneg hN _),
    ζ.unit hN,ENNReal.ofReal_one]

theorem measurable_smoothed (hN : 0 < N) (ν : Measure (Turn K)) [SFinite ν] :
    Measurable (smoothed ζ N ν) := by
  have c : Continuous (fun p : Turn K × Turn K => ζ.density N (p.2⁻¹ * p.1)) :=
    (ζ.continuous hN).comp (continuous_snd.inv.mul continuous_fst)
  exact (c.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

theorem smoothed_eq (hN : 0 < N) (ν : Measure (Turn K)) [IsFiniteMeasure ν]
    (y : Turn K) :
    ENNReal.ofReal (smoothed ζ N ν y) = ∫⁻ x, ENNReal.ofReal (ζ.density N (x⁻¹ * y)) ∂ν := by
  apply ofReal_integral_eq_lintegral_ofReal _
    (Eventually.of_forall fun x => ζ.nonneg hN (x⁻¹ * y))
  exact ((ζ.continuous hN).comp (continuous_id.inv.mul continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! One left translation changes right multiplication by x into coordinates on the final coset. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] {μ : Measure G}
    {D s N : ℕ} (ζ : Glow.Kernel G μ D s)
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

variable [BorelSpace G] [μ.IsHaarMeasure]

theorem fiber {x c : Turn K} (hx : c⁻¹*x ∈ G) (N : ℕ) {E : Set (Turn K)}
    (he : MeasurableSet E) :
    (μ.withDensity (fun g : G => ENNReal.ofReal (ζ.density N g.val)))
      ((fun g : G => x*g.val) ⁻¹' E) =
    ∫⁻ g : G in (fun g : G => c*g.val) ⁻¹' E,
        ENNReal.ofReal (ζ.density N (x⁻¹ * (c*g.val))) ∂μ := by
  let a : G := ⟨c⁻¹*x,hx⟩
  have meas (z : Turn K) : MeasurableSet ((fun g : G => z*g.val) ⁻¹' E) :=
    he.preimage (continuous_subtype_val.const_mul _).measurable
  rw [withDensity_apply _ (meas x),←lintegral_indicator (meas x),←lintegral_indicator (meas c)]
  rw [←lintegral_mul_left_eq_self
    (((fun g : G => c*g.val) ⁻¹' E).indicator
      (fun g => ENNReal.ofReal (ζ.density N (x⁻¹*(c*g.val))))) a]
  apply lintegral_congr
  intro g
  have eq : c*(a*g).val = x*g.val := by
    rw [Subgroup.coe_mul,←mul_assoc]
    exact congrArg (· * g.val) (mul_inv_cancel_left _ _)
  simp only [Set.indicator,mem_preimage,eq,inv_mul_cancel_left]

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! A signed coset factor is translated to the subgroup and conjugated by the remaining deterministic suffix. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Port

variable {T : Type*} [Group T] {G : Subgroup T} {x c t : T}

/-- A Boolean sign records inversion in a fixed ordered product. -/
def signed (b : Bool) (x : T) := if b then x⁻¹ else x

theorem unsigned (b : Bool) (x : T) : signed b (signed b x) = x := by
  cases b <;> simp [signed]

theorem signed_mem (b : Bool) (h : x ∈ G) : signed b x ∈ G := by
  cases b
  · exact h
  · exact G.inv_mem h

def twist (b : Bool) (c t x : T) := t⁻¹ * ((signed b c)⁻¹ * signed b x) * t

def undo (b : Bool) (c t y : T) := signed b (signed b c * (t*y*t⁻¹))

theorem twist_undo (b : Bool) (c t y : T) : twist b c t (undo b c t y) = y := by
  rw [twist,undo,unsigned,inv_mul_cancel_left]
  group

theorem shift_coset (b : Bool) (hc : c ∈ Subgroup.normalizer (G : Set T))
    (hx : c⁻¹*x ∈ G) : (signed b c)⁻¹ * signed b x ∈ G := by
  cases b
  · exact hx
  · change (c⁻¹)⁻¹*x⁻¹ ∈ G
    have h := (Subgroup.mem_normalizer_iff.mp hc _).mp (G.inv_mem hx)
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one] using h

theorem twist_mem (b : Bool) (hc : c ∈ Subgroup.normalizer (G : Set T))
    (ht : t ∈ Subgroup.normalizer (G : Set T)) (hx : c⁻¹*x ∈ G) :
    twist b c t x ∈ G :=
  (Subgroup.mem_normalizer_iff''.mp ht _).mp (shift_coset b hc hx)

theorem undo_mem (b : Bool) (hc : c ∈ Subgroup.normalizer (G : Set T))
    (ht : t ∈ Subgroup.normalizer (G : Set T)) (hx : x ∈ G) :
    c⁻¹*undo b c t x ∈ G := by
  have h : (signed b c)⁻¹ * (signed b c * (t*x*t⁻¹)) ∈ G := by
    rw [inv_mul_cancel_left]
    exact (Subgroup.mem_normalizer_iff.mp ht _).mp hx
  simpa only [undo,unsigned] using shift_coset b (signed_mem b hc) h

theorem continuous_signed [TopologicalSpace T] [ContinuousInv T] (b : Bool) :
    Continuous (signed (T:=T) b) := by
  cases b
  · exact continuous_id
  · exact continuous_id.inv

theorem continuous_twist [TopologicalSpace T] [IsTopologicalGroup T] (b : Bool) (c t : T) :
    Continuous (twist b c t) :=
  (((continuous_signed b).const_mul (signed b c)⁻¹).const_mul t⁻¹).mul continuous_const

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Transferring a ball-mass bound to a discretization finer than the smoothing radius. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {Γ : Type u} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Cone.Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r R M C δ η : ℝ} {D n k : ℕ}

open Cone

def allowance (M c : ℝ) (D : ℕ) := max 1 (M*(16:ℝ)^D*2/c)

theorem quantize (ν : Measure Γ) [IsProbabilityMeasure ν] (hm : 1 ≤ M)
    (hc : 0 < C) (lower : Lower μ D C) (big : 1 ≤ R) (wide : Wide ν R M D)
    {s : Set Γ} [Fintype s] {ρ : Γ → s} (hρ : Measurable ρ)
    (near : ∀ x : Γ, dist x (ρ x : Γ) < 1/(8*R)) (y : Γ) :
    Sieve.broad μ (1/(8*R)) (masses ρ ν) Subtype.val y ≤ allowance M C D := by
  let r := 1/(8*R)
  have pos : 0 < R := by linarith
  have pr : 0 < r := by unfold r; positivity
  have step : 3*r ≤ 1/R := by unfold r; field_simp; norm_num
  let B := ball y (1/R)
  let F := fun i : s => double μ r (i : Γ) y
  have integrable : Integrable (fun x => F (ρ x)) ν :=
    Integrable.comp_measurable (g:=F) (f:=ρ) Integrable.of_finite hρ
  have measurable : MeasurableSet B := measurableSet_ball
  have bound (x : Γ) : F (ρ x) ≤ B.indicator (fun _ => 1/weight μ r) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact height pr _ _
    rw [indicator_of_notMem hx]
    have far : 1/R ≤ dist x y := le_of_not_gt (fun h => hx (mem_ball.mpr h))
    have d : 2*r ≤ dist (ρ x : Γ) y := by
      linarith only [near x,far,step,dist_triangle x (ρ x : Γ) y]
    exact (double_zero μ pr d).le

  have mp : 0 < M := by linarith
  calc
    _ = ∫ x, F (ρ x) ∂ν := integrate hρ ν F
    _ ≤ ∫ x, B.indicator (fun _ => 1/weight μ r) x ∂ν :=
      integral_mono integrable ((integrable_const _).indicator measurable) bound
    _ = ν.real B * (1/weight μ r) := by
      rw [integral_indicator_const _ measurable,smul_eq_mul]
    _ ≤ M/R^D * (1/(C*(1/(16*R))^D*(1/2))) := by
      apply mul_le_mul (wide y) _ (div_nonneg zero_le_one (weight_pos μ _).le) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (funded lower big)
    _ = M*(16:ℝ)^D*2/C := by rw [div_pow,one_pow,mul_pow]; field_simp
    _ ≤ _ := le_max_right _ _

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! The pointwise representative is the density of the actual independently perturbed law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] {μ : Measure G}
    {D s N : ℕ} (ζ : Glow.Kernel G μ D s)
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

variable [BorelSpace G] [CompactSpace G] [μ.IsHaarMeasure]

theorem noise_eq (hN : 0 < N) (c : Turn K) (ν : Measure (Turn K)) [IsFiniteMeasure ν]
    (support : ∀ᵐ x ∂ν, c⁻¹*x ∈ G) :
    noise ζ N ν = (translate μ c).withDensity
      (fun y => ENNReal.ofReal (smoothed ζ N ν y)) := by
  have action : Measurable (fun p : Turn K × G => p.1 * p.2.val) :=
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).measurable
  have push : Measurable (fun g : G => c*g.val) :=
    (continuous_subtype_val.const_mul c).measurable
  have joint : Measurable (fun p : Turn K × G =>
      ENNReal.ofReal (ζ.density N (p.1⁻¹ * (c*p.2.val)))) :=
    ((ζ.continuous hN).comp (continuous_fst.inv.mul
      ((continuous_subtype_val.comp continuous_snd).const_mul c))).measurable.ennreal_ofReal
  ext E he
  rw [noise,Measure.map_apply action he,Measure.prod_apply (he.preimage action),
    withDensity_apply _ he,translate,
    setLIntegral_map he (measurable_smoothed ζ hN ν).ennreal_ofReal push]
  calc
    _ = ∫⁻ x, ∫⁻ g : G in (fun g : G => c*g.val) ⁻¹' E,
      ENNReal.ofReal (ζ.density N (x⁻¹ * (c*g.val))) ∂μ ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [support] with x hx
      exact fiber ζ hx N he
    _ = _ := by
      rw [lintegral_lintegral_swap joint.aemeasurable]
      exact lintegral_congr fun g => (smoothed_eq ζ hN ν (c*g.val)).symm

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Move all deterministic factors to the left, in the original noncommutative order. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Port

variable {T : Type*} [Group T] {k : ℕ}

/-- Deterministic factors precede each signed sample; one final factor follows. -/
def combine (b : Fin k → Bool) (a : Fin k → T) (d : T) (x : Fin k → T) :=
  (List.ofFn (fun i => a i * signed (b i) (x i))).prod * d

def suffix (v : Fin k → T) (d : T) (i : Fin k) :=
  (List.ofFn (fun j => if i < j then v j else 1)).prod * d

theorem suffix_zero (v : Fin (k+1) → T) (d : T) :
    suffix v d 0 = (List.ofFn (fun i : Fin k => v i.succ)).prod * d := by
  simp only [suffix,List.ofFn_succ,List.prod_cons,lt_self_iff_false,if_false,Fin.succ_pos,
    if_true,one_mul]

theorem suffix_succ (v : Fin (k+1) → T) (d : T) (i : Fin k) :
    suffix v d i.succ = suffix (fun j : Fin k => v j.succ) d i := by
  unfold suffix
  rw [List.ofFn_succ,List.prod_cons,if_neg (not_lt_of_ge (Fin.zero_le _)),one_mul]
  simp only [Fin.succ_lt_succ_iff]

theorem separate (v y : Fin k → T) (d : T) :
    (List.ofFn (fun i => v i * y i)).prod * d =
    ((List.ofFn v).prod * d) * (List.ofFn (fun i =>
      (suffix v d i)⁻¹ * y i * suffix v d i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons,suffix_zero,suffix_succ]
    rw [mul_assoc,ih (fun i => v i.succ) (fun i => y i.succ)]
    group

def rest (b : Fin k → Bool) (a : Fin k → T) (d : T) (c : Fin k → T) :=
  suffix (fun i => a i * signed (b i) (c i)) d

theorem rest_mem (S : Subgroup T) {a c : Fin k → T} {d : T}
    (b : Fin k → Bool) (ha : ∀ i, a i ∈ S) (hd : d ∈ S) (hc : ∀ i, c i ∈ S)
    (i : Fin k) : rest b a d c i ∈ S := by
  refine S.mul_mem (S.list_prod_mem ?_) hd
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  split
  · exact S.mul_mem (ha _) (signed_mem _ (hc _))
  · exact S.one_mem

theorem decompose (b : Fin k → Bool) (a c x : Fin k → T) (d : T) :
    combine b a d x = combine b a d c *
      (List.ofFn (fun i => twist (b i) (c i) (rest b a d c i) (x i))).prod := by
  simpa only [combine,twist,rest,mul_assoc,mul_inv_cancel_left] using
    separate (fun i => a i * signed (b i) (c i))
      (fun i => (signed (b i) (c i))⁻¹ * signed (b i) (x i)) d

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Measurable charts into the subgroup. The arbitrary off-coset value is never sampled. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Port

variable {T : Type*} [Group T] {G : Subgroup T} {x c t : T}

/-- Totalize the subgroup chart by one outside the subgroup. -/
def pin (G : Subgroup T) (x : T) : G :=
  if h : x ∈ G then ⟨x,h⟩ else 1

theorem pin_of_mem (h : x ∈ G) : (pin G x).val = x := by rw [pin,dif_pos h]

def chart (G : Subgroup T) (b : Bool) (c t x : T) := pin G (twist b c t x)

theorem chart_in (b : Bool) (hc : c ∈ Subgroup.normalizer (G : Set T))
    (ht : t ∈ Subgroup.normalizer (G : Set T)) (hx : c⁻¹*x ∈ G) :
    (chart G b c t x).val = twist b c t x := pin_of_mem (twist_mem b hc ht hx)

variable [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem pin_measurable (G : Subgroup T) [MeasurableSpace G] [BorelSpace G] [CompactSpace G] :
    Measurable (pin G) := by
  have closed : IsClosed (G : Set T) := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have embedding : MeasurableEmbedding (fun g : G => g.val) :=
    closed.isClosedEmbedding_subtypeVal.measurableEmbedding
  apply embedding.measurable_comp_iff.mp
  have eq : (fun g : G => g.val) ∘ pin G = (G : Set T).piecewise id (fun _ => 1) := by
    funext x
    by_cases h : x ∈ G <;> simp [pin,Set.piecewise,h]
  rw [eq]
  exact Measurable.piecewise closed.measurableSet measurable_id measurable_const

theorem chart_measurable [IsTopologicalGroup T] (G : Subgroup T)
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (b : Bool) (c t : T) :
    Measurable (chart G b c t) :=
  (pin_measurable G).comp (continuous_twist b c t).measurable

variable {K : Type*} [Fintype K]

theorem signed_dist (b : Bool) (x y : Turn K) :
    dist (signed b x) (signed b y) = dist x y := by
  cases b
  · rfl
  · exact Whirl.inv_metric _ _

theorem twist_dist (b : Bool) (c t x y : Turn K) :
    dist (twist b c t x) (twist b c t y) = dist x y := by
  unfold twist
  change Rotor.gap _ _ = _
  rw [Rotor.right,Rotor.left,Rotor.left]
  exact signed_dist b x y

end Port
end CutOverlaps.Dictionary.MetricCode
end
