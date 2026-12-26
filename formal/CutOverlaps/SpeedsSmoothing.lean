import CutOverlaps.BandsCosets
import CutOverlaps.BandsMeasures
import CutOverlaps.SmoothingBalls
import CutOverlaps.SpeedsCorrelations

/-! The mass of a cone at radius r is comparable to the ball volume at radius min(r,1). -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

open Regular Cone Sieve
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {B M θ η δ : ℝ}

theorem weight_upper (μ : Measure G) [IsProbabilityMeasure μ] (pr : 0 < r) :
    weight μ r ≤ μ.real (ball 1 r) := by
  let S : Set G := ball 1 r
  have ms : MeasurableSet S := measurableSet_ball
  have h : ∀ x : G, bump r 1 x ≤ S.indicator (fun _ => (1:ℝ)) x := by
    intro x
    by_cases m : x ∈ S
    · rw [Set.indicator_of_mem m]
      exact bump_le pr _ _
    rw [Set.indicator_of_notMem m,bump_zero pr ((le_of_not_gt (mt Metric.mem_ball.mpr m)).trans_eq
      (dist_comm x 1))]
  refine (integral_mono (Regular.integ μ (bump_cont r (1:G)))
    ((integrable_const (1:ℝ)).indicator ms) h).trans_eq ?_
  rw [integral_indicator ms,setIntegral_const,smul_eq_mul,mul_one]

theorem weight_lower (μ : Measure G) [IsProbabilityMeasure μ] (pr : 0 < r) :
    μ.real (ball 1 (r/2)) ≤ 2 * weight μ r := by
  let S : Set G := ball 1 (r/2)
  have ms : MeasurableSet S := measurableSet_ball
  have h : ∀ x : G, S.indicator (fun _ => (1:ℝ)) x ≤ 2 * bump r 1 x := by
    intro x
    by_cases m : x ∈ S
    · rw [Set.indicator_of_mem m]
      have d : dist 1 x ≤ r/2 := (dist_comm _ _).trans_le (Metric.mem_ball.mp m).le
      linarith only [bump_high pr d]
    rw [Set.indicator_of_notMem m]
    exact mul_nonneg (by norm_num) (bump_nn _ _ _)
  have k := integral_mono ((integrable_const (1:ℝ)).indicator ms)
    ((Regular.integ μ (bump_cont r (1:G))).const_mul 2) h
  rw [integral_indicator ms,setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at k
  exact k

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! One height for the tests and one height for their replacement yield a quadratic exponent in the intrinsic dimension. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

open Regular Cone Sieve
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {B M θ η δ : ℝ}

def exponent (n : ℕ) : ℕ := 2 * (n+4) * (n+3)

theorem balance {P : ℝ} {d : ℕ} (big : 1024 ≤ M)
    (pb : 0 < B) (pp : 0 < P) (b : B ≤ M^d) (p : P ≤ M^((d+2)*d))
    (small : r ≤ 1 / M^(2*(d+2)*(d+1))) :
    4*r*B^2 ≤ (M⁻¹ / 2 / P)^2 := by
  have pm : 0 < M := by linarith
  have h : 16 ≤ M^2 := by nlinarith only [big]
  have cmp : 16 * r * B^2 * P^2 * M^2 ≤ 1 := by
    calc
      _ ≤ 16 * (1/M^(2*(d+2)*(d+1))) * (M^d)^2 * (M^((d+2)*d))^2 * M^2 := by gcongr
      _ ≤ M^2 * (1/M^(2*(d+2)*(d+1))) * (M^d)^2 * (M^((d+2)*d))^2 * M^2 := by gcongr
      _ = 1 := by
        rw [show 2*(d+2)*(d+1) = 2 + d*2 + (d+2)*d*2 + 2 from by ring,
          pow_add, pow_add, pow_add, pow_mul M d, pow_mul M ((d+2)*d)]
        field_simp
  field_simp
  linarith only [cmp]

theorem separation {d : ℕ} (big : 1024 ≤ M) (b : B ≤ M^d) :
    2*B*(M^(d+2))⁻¹ ≤ M⁻¹/2 := by
  have pm : 0 < M := by linarith
  calc
    _ ≤ 2*M^d*(M^(d+2))⁻¹ := by gcongr
    _ ≤ _ := by rw [pow_add]; field_simp; linarith

theorem enters {n : ℕ} (big : 1024 ≤ M) (far : 2/δ < M) (pd : 0 < δ)
    (small : r ≤ 1 / M^exponent n) : 2*r < δ := by
  have m : 1 ≤ M := by linarith
  have p : 0 < M := by linarith
  have low : M ≤ M^exponent n := le_self_pow₀ m (by unfold exponent; positivity)
  have b := small.trans (one_div_le_one_div_of_le p low)
  have c : 2 / M < δ := (div_lt_iff₀ p).mpr (by rw [mul_comm]; exact (div_lt_iff₀ pd).mp far)
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans_lt (by simpa [div_eq_mul_inv] using c)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The cone normalization ratio grows at most like the gain to the intrinsic dimension, uniformly even beyond the chart radius. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

open Regular Cone Sieve
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {B M θ η δ : ℝ}

theorem ratio (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℝ, 1 ≤ M → ∀ r : ℝ, 0 < r →
      weight μ r ≤ A * M ^ Gauge.dimension G * weight μ (M⁻¹*r) := by
  obtain ⟨c,pc,C,pC,lo,hi⟩ := Gauge.estimate G μ
  let n := Gauge.dimension G
  let H := max 1 C
  have hp : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨H * 2^(n+1) / c,by positivity,?_⟩
  intro M big r pr
  have mp := zero_lt_one.trans_le big
  let u := min r 1
  have pu : 0 < u := lt_min pr zero_lt_one
  have bu : weight μ r ≤ H * u ^ n := by
    rcases le_total r 1 with l|l
    · rw [show u = r from min_eq_left l]
      exact (weight_upper μ pr).trans ((hi r pr).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg pr.le n)))
    rw [show u = 1 from min_eq_right l,one_pow,mul_one]
    have t := (weight_upper μ pr).trans measureReal_le_one
    exact t.trans (le_max_left _ _)
  have sm : M⁻¹ * u / 2 ≤ 1 := by
    have h : M⁻¹ * u ≤ 1 := mul_le_one₀ (inv_le_one_of_one_le₀ big) pu.le (min_le_right _ _)
    linarith
  have b := (lo _ ⟨by positivity,sm⟩).trans (weight_lower μ (show 0 < M⁻¹ * u by positivity))
  have d := b.trans (mul_le_mul_of_nonneg_left
    (Resolution.weight_mono μ (by positivity) (mul_le_mul_of_nonneg_left
      (show u ≤ r from min_le_left _ _) (inv_pos.mpr mp).le)) (by norm_num))
  calc
    _ ≤ H * u ^ n := bu
    _ = H * 2^n / c * M^n * (c * (M⁻¹*u/2)^n) := by
      rw [div_pow,mul_pow,inv_pow]
      field_simp
    _ ≤ H * 2^n / c * M^n * (2 * weight μ (M⁻¹*r)) :=
      mul_le_mul_of_nonneg_left d (by positivity)
    _ = _ := by change _ = H * 2^(n+1) / c * M^n * _; ring

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! An intrinsic-dimensional bound for the cone height and its relative Lipschitz cost at every large real gain. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

open Regular Cone Sieve
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {B M θ η δ : ℝ}

theorem power_price (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ M₀ : ℝ, 1024 ≤ M₀ ∧ ∀ M ≥ M₀,
      ∃ D > (0:ℝ), Cone.Dominance μ M⁻¹ D ∧
        Sieve.price D M⁻¹ ≤ M^(Gauge.dimension G + 2) := by
  obtain ⟨A,pa,a⟩ := Cone.ratios G μ (1/4) (by norm_num)
  obtain ⟨C,pc,c⟩ := ratio μ
  refine ⟨max 1024 (20*A*C), le_max_left _ _,?_⟩
  intro M big
  obtain ⟨one,large⟩ := max_le_iff.mp big
  have pm : 0 < M := by linarith
  have hm : 1 ≤ M := by linarith
  have small : M⁻¹ ≤ 1/4 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let B := C * M^Gauge.dimension G
  have pb : 0 < B := by unfold B; positivity
  have b : ∀ r : ℝ, 0 < r → weight μ r ≤ B * weight μ (M⁻¹ * r) := c M hm
  have pt := inv_pos.mpr pm
  refine ⟨4*A*B,by positivity,?_,?_⟩
  · intro r pr x y le
    have near := le.trans ((mul_le_mul_of_nonneg_right small pr.le).trans_eq
      (show 1/4*r=r/4 by ring))
    have p := weight_pos μ r
    have q := weight_pos μ (M⁻¹*r)
    have al : weight μ r ≤ A * weight μ (r / 4) := by
      rw [←show 1/4*r = r/4 by ring]
      exact a r pr
    have prod := mul_le_mul al (b r pr) p.le (p.le.trans al)
    rw [div_le_iff₀ q]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos p)).mp
    rw [mul_one,sq]
    apply prod.trans
    calc
      _ = A*B * weight μ (M⁻¹*r) * weight μ (r/4) := by ring
      _ ≤ A*B * weight μ (M⁻¹*r) * (4 * weight μ r ^ 2 * double μ r x y) :=
        mul_le_mul_of_nonneg_left (Cone.lower μ pr near)
          (mul_nonneg (by positivity) (weight_pos μ _).le)
      _ = _ := by ring
  unfold Sieve.price
  rw [div_inv_eq_mul]
  calc
    _ ≤ 20*A*B*M := by linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ A*B by positivity)]
    _ = (20*A*C)*M^Gauge.dimension G*M := by unfold B; ring
    _ ≤ M*M^Gauge.dimension G*M := by gcongr
    _ = _ := by ring

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! A scale change with a specified exponent, for all real gains above one fixed threshold. The source need only have perfect Lie algebra for this step. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

open Regular Cone Sieve
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {B M θ η δ : ℝ}

theorem sharp (pf : brackets G = Gauge.tangent G)
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ M₀ : ℝ, 1024 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ r : ℝ, 0 < r → r ≤ 1/M^exponent (Gauge.dimension G) →
        Whirl.Sharp μ r (r/M) (1/M) := by
  obtain ⟨δ,pδ,a⟩ := chart G
  obtain ⟨N,bN,cost⟩ := power_price μ
  refine ⟨max N (2/δ+1),bN.trans (le_max_left _ _),?_⟩
  intro M hM r pr hr
  obtain ⟨n,h⟩ := max_le_iff.mp hM
  have big := bN.trans n
  have pm : 0 < M := by linarith
  have step := enters big (by linarith : 2/δ < M) pδ hr
  let d := Gauge.dimension G + 2
  have le : M ≤ M^(d+2) := le_self_pow₀ (by linarith) (by omega)
  obtain ⟨D,pD,dom,b⟩ := cost M n
  obtain ⟨E,pE,dom',p⟩ := cost _ (n.trans le)
  let B := Sieve.price D M⁻¹
  let P := Sieve.price E (M^(d+2))⁻¹
  have pt := inv_pos.mpr pm
  have ps : 0 < (M^(d+2))⁻¹ := by positivity
  have pb : 0 < B := price_pos pD pt
  have pp : 0 < P := price_pos pE ps
  have lp : P ≤ M^((d+2)*d) := by rw [pow_mul]; exact p
  have st : Sieve.Stable μ B M⁻¹ r := by
    refine ⟨pr,pb,pt,_,_,ps,pE,separation big b,dom',?_⟩
    intro t near f g hf hg
    exact (test_bound pf a step t near f g hf hg).trans (balance big pb pp b lp hr)
  have cut : M⁻¹ ≤ 1/1024 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  rw [one_div,div_eq_inv_mul]
  exact ⟨B,⟨Whirl.relax st cut,M⁻¹,D,pt,pD,dom,rfl,rfl⟩,st⟩

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Compact smoothing at exponent 2(n+4)(n+3). All fixed multipliers and coset representatives may lie anywhere in the normalizer. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

open Port Resolution
variable [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

theorem normalizer [CompactSpace G] [PreconnectedSpace G]
    (pf : brackets G = Gauge.tangent G) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ M₀ : ℝ, 1024 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ r : ℝ, 0 < r → r ≤ 1/M^exponent (Gauge.dimension G) →
      ∀ k : ℕ, 4 ≤ k → ∀ (b : Fin k → Bool) (a : Fin k → Turn K)
      (d : Turn K) (c : Fin k → Turn K),
      (∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K))) →
      d ∈ Subgroup.normalizer (G : Set (Turn K)) →
      (∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K))) →
      ∀ (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)],
        (∀ i, Cap μ (c i) r (ν i)) → Bound μ (r/M) M k (combine b a d c) (mixed b a d ν) := by
  obtain ⟨M₀,large,step⟩ := sharp pf μ
  refine ⟨M₀,large,?_⟩
  intro M hM r pr hr k four b a d c ha hd hc ν _ cap
  have big := large.trans hM
  exact Resolution.bound big (step M hM r pr hr) (div_pos pr (by linarith)) four b ha hd hc ν cap

theorem compact (A : Subgroup (Turn K)) [CompactSpace A]
    (eq : G = ⁅component A,component A⁆) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ M₀ : ℝ, 1024 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ r : ℝ, 0 < r → r ≤ 1/M^exponent (Gauge.dimension G) →
      ∀ k : ℕ, 4 ≤ k → ∀ (b : Fin k → Bool) (a : Fin k → Turn K)
      (d : Turn K) (c : Fin k → Turn K), (∀ i, a i ∈ A) → d ∈ A → (∀ i, c i ∈ A) →
      ∀ (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)],
        (∀ i, Cap μ (c i) r (ν i)) → Bound μ (r/M) M k (combine b a d c) (mixed b a d ν) := by
  letI : CompactSpace G := by rw [eq]; exact (Derived.actual A).1
  letI : PreconnectedSpace G := by rw [eq]; exact (Derived.actual A).2.1
  have discrete : ∃ δ > (0:ℝ), ∀ U ∈ G, Center.central G U → dist U 1 < δ → U = 1 := by
    rw [eq,←Derived.exact_derived]
    exact Center.discrete A
  have pf := Infinitesimal.perfect (isPreconnected_iff_preconnectedSpace.mpr
    (inferInstance : PreconnectedSpace G)) discrete
  have norm : A ≤ Subgroup.normalizer (G : Set (Turn K)) := by
    rw [eq]
    exact Appendix.normalizes A
  obtain ⟨M₀,large,step⟩ := normalizer pf μ
  refine ⟨M₀,large,?_⟩
  intro M hM r pr hr k four b a d c ha hd hc ν _ cap
  exact step M hM r pr hr k four b a d c (fun i => norm (ha i)) (norm hd)
    (fun i => norm (hc i)) ν cap

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end
