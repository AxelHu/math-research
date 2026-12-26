import CutOverlaps.BandsMeasures

/-! Conjugation by a normalizing ambient isometry preserves the compactly supported kernel. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

def turn (ht : t ∈ Subgroup.normalizer (G : Set (Turn K))) : G →* G where
  toFun z := ⟨t*z.val*t⁻¹,(Subgroup.mem_normalizer_iff.mp ht _).mp z.property⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change t * (a.val*b.val) * t⁻¹ = t * a.val * t⁻¹ * (t * b.val * t⁻¹)
    group

theorem turn_iso (ht : t ∈ Subgroup.normalizer (G : Set (Turn K))) :
    Isometry (turn ht) := by
  rw [isometry_iff_dist_eq]
  intro u v
  exact (Rotor.right t⁻¹ (t*u.val) (t*v.val)).trans (Rotor.left t u.val v.val)

theorem turn_onto (ht : t ∈ Subgroup.normalizer (G : Set (Turn K))) :
    Function.Surjective (turn ht) := by
  intro u
  refine ⟨turn ((Subgroup.normalizer _).inv_mem ht) u, ?_⟩
  apply Subtype.ext
  change t * (t⁻¹ * u.val * t⁻¹⁻¹) * t⁻¹ = u.val
  group

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem turn_double (ht : t ∈ Subgroup.normalizer (G : Set (Turn K)))
    (μ : Measure G) [μ.IsHaarMeasure] (r : ℝ) (u v : G) :
    double μ r (turn ht u) (turn ht v) = double μ r u v :=
  double_auto μ (turn ht) (turn_iso ht) (turn_onto ht) r u v

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! In normalizer charts, inversion and all deterministic letters act by kernel symmetries. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

def atBase (G : Subgroup (Turn K)) (c x : Turn K) := pin G (c⁻¹*x)

theorem atBase_val (hx : c⁻¹*x ∈ G) : (atBase G c x).val = c⁻¹*x := pin_of_mem hx

theorem atBase_mul (c : Turn K) (z : G) : atBase G c (c*z.val) = z := by
  apply Subtype.ext
  rw [atBase_val (by rw [inv_mul_cancel_left]; exact z.property), inv_mul_cancel_left]

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure]

theorem factor (b : Bool) (hc : c ∈ Subgroup.normalizer (G : Set (Turn K)))
    (ht : t ∈ Subgroup.normalizer (G : Set (Turn K))) :
    ∃ L : G → G, Function.Surjective L ∧
      (∀ u v, double μ r (L u) (L v) = double μ r u v) ∧
      ∀ x, c⁻¹*x ∈ G → chart G b c t x = L (atBase G c x) := by
  have h := (Subgroup.normalizer _).inv_mem ht
  cases b
  · refine ⟨turn h,turn_onto h,turn_double h μ r,?_⟩
    intro x hx
    apply Subtype.ext
    rw [chart_in false hc ht hx]
    change t⁻¹ * (c⁻¹*x) * t = t⁻¹ * (atBase G c x).val * t⁻¹⁻¹
    rw [atBase_val hx,inv_inv]
  · have w := (Subgroup.normalizer _).mul_mem h hc
    refine ⟨fun z => turn w z⁻¹, (turn_onto w).comp inv_surjective,?_,?_⟩
    · intro u v
      rw [turn_double, double_inv]
    intro x hx
    apply Subtype.ext
    rw [chart_in true hc ht hx]
    change t⁻¹ * (c⁻¹⁻¹*x⁻¹) * t =
      t⁻¹*c * (atBase G c x).val⁻¹ * (t⁻¹*c)⁻¹
    rw [atBase_val hx]
    group

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! Read a blurred law in ordinary coset coordinates. Every signed product chart retains the original cap. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

def profile (μ : Measure G) (c : Turn K) (r : ℝ) (ν : Measure (Turn K)) (y : G) :=
  ∫ x, double μ r y (atBase G c x) ∂ν

structure Cap (μ : Measure G) (c : Turn K) (r : ℝ) (ν : Measure (Turn K)) : Prop where
  support : ∀ᵐ x ∂ν, c⁻¹*x ∈ G
  upper : ∀ y : G, profile μ c r ν y ≤ 5/2

theorem pull {ν : Measure (Turn K)} (h : Cap μ c r ν) (b : Bool)
    (hc : c ∈ Subgroup.normalizer (G : Set (Turn K)))
    (ht : t ∈ Subgroup.normalizer (G : Set (Turn K))) :
    bounded μ r (ν.map (chart G b c t)) := by
  intro y
  obtain ⟨L,onto,iso,point⟩ := factor (μ:=μ) (r:=r) b hc ht
  obtain ⟨u,rfl⟩ := onto y
  rw [integral_map (chart_measurable G _ _ _).aemeasurable
    (double_density μ r (L u)).cont.aestronglyMeasurable]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.upper u)
  filter_upwards [h.support] with x hx
  exact (congrArg (double μ r (L u)) (point x hx)).trans (iso u (atBase G c x))

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! The actual product on the ambient group is read at the same output coset by the convolution estimate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

variable {ξ : Measure (Fin k → G)} {ν : Measure (Turn K)}

theorem measurable_base (G : Subgroup (Turn K)) [MeasurableSpace G] [BorelSpace G]
    [CompactSpace G] (c : Turn K) : Measurable (atBase G c) :=
  (pin_measurable G).comp (continuous_id.const_mul c⁻¹).measurable

theorem profile_map (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (c : Turn K) (r : ℝ) (ξ : Measure (Fin k → G)) (y : G) :
    profile μ c r (ξ.map (Port.carry c)) y = ∫ x, double μ r y (List.ofFn x).prod ∂ξ := by
  have m : Measurable (fun x => double μ r y (atBase G c x)) := (double_density μ r y).cont.measurable.comp (measurable_base G c)
  rw [profile, integral_map (continuous_carry _).measurable.aemeasurable m.aestronglyMeasurable]
  simp only [Port.carry, atBase_mul]

theorem carried (c : Turn K) (ξ : Measure (Fin k → G)) :
    ∀ᵐ z ∂ξ.map (Port.carry c), c⁻¹*z ∈ G := by
  have mc : MeasurableSet {z : Turn K | c⁻¹*z ∈ G} :=
    (IsCompact.isClosed (isCompact_iff_compactSpace.mpr ‹CompactSpace G›)).measurableSet.preimage
      (continuous_id.const_mul c⁻¹).measurable
  rw [ae_map_iff (continuous_carry _).measurable.aemeasurable mc]
  exact Eventually.of_forall fun x => by rw [Port.carry,inv_mul_cancel_left]; exact Subtype.property _

variable [PreconnectedSpace G]

theorem signed_bound (sharp : Whirl.Sharp μ r s η) (pe : 0 < ε)
    (small : 2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2) (ps : 0 < s) (many : l+4 ≤ k)
    (b : Fin k → Bool) {a c : Fin k → Turn K} {d : Turn K}
    (ha : ∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (hd : d ∈ Subgroup.normalizer (G : Set (Turn K)))
    (hc : ∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)]
    (cap : ∀ i, Cap μ (c i) r (ν i)) :
    (∀ᵐ x ∂mixed b a d ν, (combine b a d c)⁻¹*x ∈ G) ∧
    ∀ y, |profile μ (combine b a d c) s (mixed b a d ν) y - 1| ≤ ε := by
  rw [mixed_eq b ha hd hc ν (fun i => (cap i).support)]
  refine ⟨carried _ _,?_⟩
  intro y
  rw [profile_map]
  let coord := fun i => chart G (b i) (c i) (rest b a d c i)
  let pulls := fun i => (ν i).map (coord i)
  haveI prob (i) : IsProbabilityMeasure (pulls i) :=
    Measure.isProbabilityMeasure_map (chart_measurable G _ _ _).aemeasurable
  exact continuum sharp pe small ps many pulls
    (fun i => pull (cap i) (b i) (hc i) (rest_mem _ b ha hd hc i)) y

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! An independent bounded-displacement noise with probability density the double cone. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open scoped ENNReal
open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

variable {ν σ : Measure (Turn K)} [IsFiniteMeasure ν]

theorem integrable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (c : Turn K) (r : ℝ) (ν : Measure (Turn K)) [IsFiniteMeasure ν] (y : G) :
    Integrable (fun x => double μ r y (atBase G c x)) ν := by
  have cf := (double_density μ r y).cont
  exact (integrable_map_measure cf.aestronglyMeasurable (measurable_base G c).aemeasurable).mp
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem profile_eq (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (c : Turn K) (r : ℝ) (ν : Measure (Turn K)) [IsFiniteMeasure ν] (y : G) :
    ENNReal.ofReal (profile μ c r ν y) =
      ∫⁻ x, ENNReal.ofReal (double μ r y (atBase G c x)) ∂ν :=
  ofReal_integral_eq_lintegral_ofReal (integrable μ c r ν y)
    (Eventually.of_forall fun _ => (double_density μ r y).nn _)

def blur (μ : Measure G) (r : ℝ) :=
  μ.withDensity (fun z : G => ENNReal.ofReal (double μ r 1 z))

def addNoise (μ : Measure G) (r : ℝ) (ν : Measure (Turn K)) : Measure (Turn K) :=
  (ν.prod (blur μ r)).map (fun p : Turn K × G => p.1 * p.2.val)

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem blur_probability (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (r : ℝ) :
    IsProbabilityMeasure (blur μ r) := by
  have den := double_density μ r 1
  refine ⟨?_⟩
  rw [blur,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integ μ den.cont) (Eventually.of_forall den.nn),
    den.mean, ENNReal.ofReal_one]

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] [CompactSpace G] in
theorem short (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (pr : 0 < r) :
    ∀ᵐ z ∂blur μ r, dist 1 z < 2*r := by
  have bad : MeasurableSet {z : G | ¬dist 1 z < 2*r} :=
    (measurableSet_lt (measurable_const.dist measurable_id) measurable_const).compl
  rw [ae_iff, blur, withDensity_apply _ bad, ←lintegral_indicator bad]
  have zero : ({z : G | ¬dist 1 z < 2*r}).indicator
      (fun z => ENNReal.ofReal (double μ r 1 z)) = 0 := by
    funext z
    by_cases h : dist 1 z < 2*r
    · exact indicator_of_notMem (show z ∉ {x : G | ¬dist 1 x < 2*r} from fun k => k h) _
    · simp [double_zero μ pr (le_of_not_gt h)]
  simp only [zero,Pi.zero_apply,lintegral_zero]

omit [CompactSpace G] [IsProbabilityMeasure μ] in
theorem slice {E : Set (Turn K)} (he : MeasurableSet E) (hx : c⁻¹*x ∈ G) (r : ℝ) :
    blur μ r ((fun g : G => x*g.val) ⁻¹' E) =
    ∫⁻ g : G in (fun g : G => c*g.val) ⁻¹' E,
      ENNReal.ofReal (double μ r g (atBase G c x)) ∂μ := by
  let a := atBase G c x
  have meas (z : Turn K) : MeasurableSet ((fun g : G => z*g.val) ⁻¹' E) :=
    he.preimage (continuous_subtype_val.const_mul _).measurable
  rw [blur,withDensity_apply _ (meas x),←lintegral_indicator (meas x),
    ←lintegral_indicator (meas c)]
  rw [←lintegral_mul_left_eq_self
    (((fun g : G => c*g.val) ⁻¹' E).indicator
      (fun g => ENNReal.ofReal (double μ r g (atBase G c x)))) a]
  apply lintegral_congr
  intro g
  have eq : c*(a*g).val = x*g.val := by
    rw [Subgroup.coe_mul,←mul_assoc]
    exact congrArg (· * g.val) ((congrArg (c * ·) (atBase_val hx)).trans
      (mul_inv_cancel_left c x))
  have same : double μ r (a*g) (atBase G c x) = double μ r 1 g := by
    simpa only [mul_one,a] using (double_left μ r g 1 a).trans (double_symm μ r g 1)
  simp only [Set.indicator,mem_preimage,eq,same]
end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! The profile is a continuous version of the density after multiplying by an independent double-cone variable. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open scoped ENNReal
open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

variable {ν σ : Measure (Turn K)} [IsFiniteMeasure ν]

theorem joint (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (c : Turn K) (r : ℝ) : Measurable (fun p : Turn K × G =>
    ENNReal.ofReal (double μ r p.2 (atBase G c p.1))) := by
  have h : Measurable (fun p : Turn K × G => p.2⁻¹ * atBase G c p.1) :=
    measurable_snd.inv.mul ((measurable_base G c).comp measurable_fst)
  have eq (x y : G) : double μ r x y = double μ r 1 (x⁻¹*y) := by
    simpa only [inv_mul_cancel] using (double_left μ r x y x⁻¹).symm
  simp_rw [fun p : Turn K × G => eq p.2 (atBase G c p.1)]
  exact ((double_density μ r 1).cont.measurable.comp h).ennreal_ofReal

theorem density (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (r : ℝ) (support : ∀ᵐ x ∂ν, c⁻¹*x ∈ G) :
    addNoise μ r ν =
      (μ.withDensity (fun y => ENNReal.ofReal (profile μ c r ν y))).map
        (fun y : G => c*y.val) := by
  have action : Measurable (fun p : Turn K × G => p.1 * p.2.val) :=
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).measurable
  have push : Measurable (fun g : G => c*g.val) :=
    (continuous_subtype_val.const_mul c).measurable
  haveI := blur_probability μ r
  ext E he
  rw [addNoise,Measure.map_apply action he,Measure.prod_apply (he.preimage action),
    Measure.map_apply push he,withDensity_apply _ (he.preimage push)]
  calc
    _ = ∫⁻ x, ∫⁻ g : G in (fun g : G => c*g.val) ⁻¹' E,
      ENNReal.ofReal (double μ r g (atBase G c x)) ∂μ ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [support] with x hx
      exact slice he hx r
    _ = _ := by
      rw [lintegral_lintegral_swap (joint μ c r).aemeasurable]
      exact lintegral_congr fun g => (profile_eq μ c r ν g).symm

theorem profile_cost (pr : 0 < r) (ν : Measure (Turn K)) [IsProbabilityMeasure ν]
    (c : Turn K) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (y z : G) :
    profile μ c r ν y - profile μ c r ν z ≤ dist y z / r / weight μ r := by
  rw [profile,profile,← integral_sub (integrable μ c r ν y) (integrable μ c r ν z)]
  calc
    _ ≤ ∫ _x : Turn K, dist y z / r / weight μ r ∂ν := by
      refine integral_mono ((integrable μ c r ν y).sub (integrable μ c r ν z))
        (integrable_const _) ?_
      intro x
      simp only
      rw [double_symm μ r y, double_symm μ r z]
      exact Cone.double_cost μ pr _ _ _
    _ = _ := by simp

theorem regular (pr : 0 < r) (ν : Measure (Turn K)) [IsProbabilityMeasure ν]
    (c : Turn K) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    Continuous (profile μ c r ν) := by
  have pw := weight_pos μ r
  refine continuous_of_test (c:=1/r/weight μ r) (by positivity) ?_
  intro y z
  rw [show 1/r/weight μ r * dist y z = dist y z/r/weight μ r by ring]
  exact abs_sub_le_iff.mpr ⟨profile_cost pr ν c μ y z,by
    rw [dist_comm]
    exact profile_cost pr ν c μ z y⟩

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] [CompactSpace G] [BorelSpace G]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem double_formula (μ : Measure G) (r : ℝ) (y : G) :
    double μ r 1 y = ∫ z, cone μ r 1 z * cone μ r 1 (z⁻¹*y) ∂μ := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  have eq : cone μ r 1 (z⁻¹*y) = cone μ r z y := by
    simpa only [inv_mul_cancel] using cone_left μ r z y z⁻¹
  simp only [eq, cone_symm μ r z y]

theorem dominated (support : ∀ᵐ x ∂ν, c⁻¹*x ∈ G)
    (bound : ∀ y, |profile μ c s ν y - 1| ≤ 1/4)
    (le : σ ≤ (2:ℝ≥0∞) • ν) : Cap μ c s σ := by
  constructor
  · exact ae_mono le (Measure.ae_smul_measure support _)
  intro y
  let F : Turn K → ℝ := fun x => double μ s y (atBase G c x)
  have pos : 0 ≤ᶠ[ae ((2:ℝ≥0∞) • ν)] F :=
    Eventually.of_forall fun _ => (double_density μ s y).nn _
  have ok : Integrable F ((2:ℝ≥0∞) • ν) :=
    (integrable μ c s ν y).smul_measure (by norm_num)
  have b := integral_mono_measure le pos ok
  rw [integral_smul_measure, smul_eq_mul] at b
  norm_num only [ENNReal.toReal_ofNat] at b
  change profile μ c s σ y ≤ 2*profile μ c s ν y at b
  linarith only [b, (abs_le.mp (bound y)).2]

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! One bound for all lengths, with the factors allowed to sit in different cosets or appear inverted. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open scoped ENNReal
open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

variable {ν σ : Measure (Turn K)}

structure Bound (μ : Measure G) (s M : ℝ) (k : ℕ) (c : Turn K)
    (ν : Measure (Turn K)) : Prop where
  coset : ∀ᵐ x ∂ν, c⁻¹*x ∈ G
  density_eq : addNoise μ s ν =
    (μ.withDensity (fun y => ENNReal.ofReal (profile μ c s ν y))).map
      (fun y : G => c*y.val)
  continuous : Continuous (profile μ c s ν)
  error : ∀ l : ℕ, l+4 ≤ k → ∀ y : G,
    (profile μ c s ν y - 1)^2 ≤ 2 * (2 * (3/4:ℝ)^l + 8/M)
  quarter : 20 ≤ k → ∀ y, |profile μ c s ν y - 1| ≤ 1/4
  transfer : 20 ≤ k → ∀ σ : Measure (Turn K), σ ≤ (2:ℝ≥0∞) • ν → Cap μ c s σ

omit [BorelSpace (Turn K)] [BorelSpace G] [CompactSpace G]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem quarter {M : ℝ} (big : 1024 ≤ M) (h : 20 ≤ k)
    (error : ∀ l : ℕ, l+4 ≤ k → ∀ y : G,
      (profile μ c s ν y - 1)^2 ≤ 2 * (2 * (3/4:ℝ)^l + 8/M)) (y : G) :
    |profile μ c s ν y - 1| ≤ 1/4 := by
  have a := error 16 h y
  have b := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8 by norm_num)
    (show (0:ℝ) < 1024 by norm_num) big
  rw [abs_le]
  constructor <;> nlinarith only [a,b]

variable [PreconnectedSpace G] {M : ℝ}

theorem bound (big : 1024 ≤ M) (sharp : Whirl.Sharp μ r s (1/M))
    (ps : 0 < s) (four : 4 ≤ k)
    (b : Fin k → Bool) {a c : Fin k → Turn K} {d : Turn K}
    (ha : ∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (hd : d ∈ Subgroup.normalizer (G : Set (Turn K)))
    (hc : ∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)]
    (cap : ∀ i, Cap μ (c i) r (ν i)) :
    Bound μ s M k (combine b a d c) (mixed b a d ν) := by
  have pos : 0 < M := by linarith
  let v (l : ℕ) := 2 * (2 * (3/4:ℝ)^l + 8/M)
  have good (l : ℕ) : 0 < v l := by unfold v; positivity
  have stage (l : ℕ) (h : l+4 ≤ k) :=
    signed_bound sharp (Real.sqrt_pos.mpr (good l))
      (show 2 * (2 * (3/4:ℝ)^l + 8*(1/M)) ≤ (Real.sqrt (v l))^2 by
        rw [Real.sq_sqrt (good l).le]; unfold v; exact le_of_eq (by ring))
      ps h b ha hd hc ν cap
  have support := (stage 0 four).1
  have cost (l : ℕ) (h : l+4 ≤ k) (y : G) :
      (profile μ (combine b a d c) s (mixed b a d ν) y - 1)^2 ≤ v l := by
    have p := (stage l h).2 y
    simpa only [sq_abs,Real.sq_sqrt (good l).le] using pow_le_pow_left₀ (abs_nonneg _) p 2
  have nice := fun h : 20 ≤ k => quarter big h cost
  exact ⟨support, density μ s support, regular ps _ _ _, cost, nice,
    fun h _ le => dominated support (nice h) le⟩

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! Smoothing with bounded displacement on the actual derived subgroup. No restriction to dyadic gains or finite atomic factors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution

open scoped ENNReal
open Port
variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {c t x : Turn K} {r s η ε : ℝ} {k l : ℕ}

variable {ν σ : Measure (Turn K)}

omit [CompactSpace G] in
theorem compact (A : Subgroup (Turn K)) [CompactSpace A]
    (eq : G = ⁅component A,component A⁆) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ D : ℕ, 0 < D ∧ ∃ M₀ : ℝ, 1024 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ r : ℝ, 0 < r → r ≤ 1/M^D →
      ∀ k : ℕ, 4 ≤ k → ∀ (b : Fin k → Bool) (a : Fin k → Turn K)
      (d : Turn K) (c : Fin k → Turn K), (∀ i, a i ∈ A) → d ∈ A → (∀ i, c i ∈ A) →
      ∀ (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)],
        (∀ i, Cap μ (c i) r (ν i)) → Bound μ (r/M) M k (combine b a d c) (mixed b a d ν) := by
  letI : CompactSpace G := by rw [eq]; exact (Derived.actual A).1
  letI : PreconnectedSpace G := by rw [eq]; exact (Derived.actual A).2.1
  have speed : ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ m : ℕ, Covar.Speeds G m (C*((m:ℝ)+1)^d) := by
    rw [eq,←Derived.exact_derived]
    exact Covar.polynomial_speeds A
  have norm : A ≤ Subgroup.normalizer (G : Set (Turn K)) := by
    rw [eq]
    exact Appendix.normalizes A
  obtain ⟨D,pd,M₀,large,step⟩ := windows (Cone.ratios G μ) speed
  refine ⟨D,pd,M₀,large,?_⟩
  intro M hM r pr hr k four b a d c ha hd hc ν _ cap
  have big := large.trans hM
  exact bound big (step M hM r pr hr) (div_pos pr (by linarith)) four b
    (fun i => norm (ha i)) (norm hd) (fun i => norm (hc i)) ν cap

end Resolution
end CutOverlaps.Dictionary.MetricCode
end
