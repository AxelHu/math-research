import CutOverlaps.SmoothingBalls
import CutOverlaps.SmoothingPolynomials

/-! Explicit scalar estimates for the normalization, uniform over the degree parameter. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

variable {s D N : ℕ} {a A Z Q : ℝ}

theorem invert_low (hN : 0 < N) (pa : 0 < a) (lo : a/(N:ℝ)^D ≤ Z) :
    Z⁻¹ ≤ (1/a)*(N:ℝ)^D := by
  have z : 0 < Z := lt_of_lt_of_le (by positivity) lo
  refine (inv_anti₀ (by positivity) lo).trans_eq ?_
  field_simp

theorem invert_high (hN : 0 < N) (pA : 0 < A) (pz : 0 < Z)
    (hi : Z ≤ A/(N:ℝ)^D) :
    (1/A)*(N:ℝ)^D ≤ Z⁻¹ := by
  exact (show (1/A)*(N:ℝ)^D = (A/(N:ℝ)^D)⁻¹ by field_simp).le.trans (inv_anti₀ pz hi)

theorem ratio (hN : 0 < N) (pa : 0 < a) (pA : 0 < A)
    (lo : a/(N:ℝ)^D ≤ Z) (hi : (N:ℝ)*Q ≤ A/(N:ℝ)^D) :
    Z⁻¹*Q ≤ (A/a)/(N:ℝ) := by
  have pz : 0 < Z := lt_of_lt_of_le (by positivity) lo
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = Z⁻¹*((N:ℝ)*Q) := by ring
    _ ≤ ((1/a)*(N:ℝ)^D) * (A/(N:ℝ)^D) :=
      (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr pz.le)).trans
        (mul_le_mul_of_nonneg_right (invert_low hN pa lo) (by positivity))
    _ = _ := by field_simp

theorem normalized_near (hN : 0 < N) (pA : 0 < A) (pz : 0 < Z)
    (hi : Z ≤ A/(N:ℝ)^D) {c : ℝ}
    (small : c ≤ 1/8) (hc : c ≤ (1/2)^(2*s)/A)
    (U : Turn K) (near : Whirl.frobenius U 1 ≤ c/N) :
    c*(N:ℝ)^D ≤ Z⁻¹*raw s N U := by
  have localLow := raw_near s hN U (near.trans (div_le_div_of_nonneg_right small (by positivity)))
  calc
    _ ≤ ((1/2)^(2*s)/A)*(N:ℝ)^D := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (1/A)*(N:ℝ)^D*(1/2)^(2*s) := by ring
    _ ≤ _ := mul_le_mul (invert_high hN pA pz hi) localLow (by positivity) (by positivity)

theorem normalized_upper (hN : 0 < N) (pa : 0 < a) (lo : a/(N:ℝ)^D ≤ Z)
    {C : ℝ} (big : 1/a ≤ C) (s : ℕ) (U : Turn K) :
    Z⁻¹*raw s N U ≤ C*(N:ℝ)^D := by
  have pz : 0 < Z := lt_of_lt_of_le (by positivity) lo
  exact (mul_le_of_le_one_right (inv_nonneg.mpr pz.le) (raw_le s hN U)).trans
    ((invert_low hN pa lo).trans (mul_le_mul_of_nonneg_right big (by positivity)))

theorem normalized_lip (hN : 0 < N) (pa : 0 < a) (lo : a/(N:ℝ)^D ≤ Z)
    {C : ℝ} (big : (8*s)/a ≤ C) (U V : Turn K) :
    |Z⁻¹*raw s N U - Z⁻¹*raw s N V| ≤ C*(N:ℝ)^(D+1)*dist U V := by
  have pz : 0 < Z := lt_of_lt_of_le (by positivity) lo
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pz)]
  refine (mul_le_mul (invert_low hN pa lo) (raw_lip s hN U V) (abs_nonneg _)
    (by positivity)).trans ?_
  rw [pow_succ]
  exact (show _ = ((8*s)/a)*((N:ℝ)^D*N)*dist U V by ring).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right big (by positivity)) dist_nonneg)

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Normalize the family simultaneously for all positive integers. The constants in the near bound and the moment estimate are independent of N. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open Metric
variable {G : Subgroup (Turn K)} [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] {s D N : ℕ}

def normalized (μ : Measure G) (s N : ℕ) (U : Turn K) : ℝ :=
  (mass μ s N)⁻¹ * raw s N U

theorem exists_kernel (b : Balls G μ D) (hs : D+2 < s) :
    Nonempty (Kernel G μ D s) := by
  obtain ⟨a,pa,A,pA,bounds⟩ := b.comparison hs
  let c := min (1/8) ((1/2)^(2*s)/A)
  let C := max (max 1 (A/a)) (max (1/a) ((8*s)/a))
  have za {N : ℕ} (hN : 0 < N) : 0 < mass μ s N :=
    lt_of_lt_of_le (by positivity) (bounds N hN).1
  refine ⟨⟨normalized μ s,c,C,by unfold c; positivity,
    (le_max_left _ _).trans (le_max_left _ _),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun hN U => mul_nonneg (inv_nonneg.mpr (za hN).le) (raw_nonneg _ _ _)
  · exact fun hN => continuous_const.mul (raw_continuous s hN)
  · intro N hN U V
    rw [normalized,raw_conj,normalized]
  · intro N hN
    simp only [normalized,integral_const_mul]
    exact inv_mul_cancel₀ (za hN).ne'
  · intro N hN U near
    exact normalized_near hN pA (za hN) (bounds N hN).2.1
      (min_le_left _ _) (min_le_right _ _) U near
  · intro N hN
    simp only [normalized,mul_left_comm (Whirl.frobenius _ 1) (mass μ s N)⁻¹,
      integral_const_mul]
    have ca : A/a ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    exact (ratio hN pa pA (bounds N hN).1 (bounds N hN).2.2).trans
      (div_le_div_of_nonneg_right ca (by positivity))
  · intro N hN U
    exact normalized_upper hN pa (bounds N hN).1
      ((le_max_left _ _).trans (le_max_right _ _)) s U
  · intro N hN U V
    exact normalized_lip hN pa (bounds N hN).1
      ((le_max_right _ _).trans (le_max_right _ _)) U V
  intro N _
  exact (raw_degree s N).scale (mass μ s N)⁻¹

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Integrating the density on a slightly enlarged ball captures a fixed mass from every nearby input point of the same left coset. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open Metric
variable {G : Subgroup (Turn K)} [MeasurableSpace G]
    {μ : Measure G} {s D N : ℕ}

def radius (k : Kernel G μ D s) := min 1 (k.c / width K)

theorem radius_pos (k : Kernel G μ D s) : 0 < radius k :=
  lt_min zero_lt_one (div_pos k.pos width_pos)

theorem radius_le (k : Kernel G μ D s) : radius k ≤ 1 := min_le_left _ _

omit [MeasurableSpace G] in
theorem relative (c : Turn K) (u y : G) :
    dist ((c*u.val)⁻¹*(c*y.val)) (1 : Turn K) = dist y u := by
  have e := Rotor.left (c*u.val)⁻¹ (c*y.val) (c*u.val)
  rw [inv_mul_cancel] at e
  exact e.trans (Rotor.left _ _ _)

theorem near_coset (k : Kernel G μ D s) (hN : 0 < N) (c : Turn K) (u y : G)
    (hy : y ∈ ball u (radius k / N)) :
    k.c*(N:ℝ)^D ≤ k.density N ((c*u.val)⁻¹*(c*y.val)) := by
  refine k.near hN _ ((width_cost _ _).trans ?_)
  rw [relative]
  have pw : 0 < width K := width_pos
  refine (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le pw.le).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  exact (le_div_iff₀ pw).mp (min_le_right _ _)

variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem local_mass (k : Kernel G μ D s) {b : ℝ}
    (lo : ∀ r ∈ Ioc (0:ℝ) 1, b*r^D ≤ μ.real (ball 1 r)) {R : ℝ} (hr : 1 ≤ R)
    (c : Turn K) (x u : G) (close : dist u x < 1/R) :
    b*(radius k)^D*k.c ≤ ∫ y in ball x (2/R),
      k.density ⌈R⌉₊ ((c*u.val)⁻¹*(c*y.val)) ∂μ := by
  have pr : 0 < R := zero_lt_one.trans_le hr
  let N := ⌈R⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr pr
  have nR : R ≤ (N:ℝ) := Nat.le_ceil R
  let r := radius k / N
  have rp : 0 < r := div_pos (radius_pos k) (by positivity)
  have rs : r ≤ 1/R := div_le_div₀ zero_le_one (radius_le k) pr nR
  have r1 : r ≤ 1 := rs.trans ((div_le_iff₀ pr).mpr (by simpa using hr))
  let f (y : G) := k.density N ((c*u.val)⁻¹*(c*y.val))
  have ci : Continuous f := (k.continuous hN).comp
    (continuous_const.mul (continuous_const.mul continuous_subtype_val))
  have inc : ball u r ⊆ ball x (2/R) := by
    intro y hy
    rw [mem_ball]
    refine (dist_triangle y u x).trans_lt ?_
    exact (add_lt_add ((mem_ball.mp hy).trans_le rs) close).trans_eq (by ring)
  have comp : (∫ _y in ball u r, k.c*(N:ℝ)^D ∂μ) ≤ ∫ y in ball u r, f y ∂μ :=
    integral_mono_ae (integrable_const _)
      (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_restrict_mem measurableSet_ball |>.mono (fun y hy => near_coset k hN c u y hy))
  rw [setIntegral_const,smul_eq_mul,Gauge.uniform G μ u] at comp
  have hi : Integrable f μ := ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (comp.trans (setIntegral_mono_set hi.integrableOn
    (Filter.Eventually.of_forall fun y => k.nonneg hN _) (Filter.Eventually.of_forall inc)))
  have p := k.pos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (lo r ⟨rp,r1⟩) (by positivity))
  unfold r
  rw [div_pow]
  field_simp

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! A bounded smoothed density controls the original law at scale 1/R. The input space can be the ambient group or the subgroup itself. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open Metric
variable {G : Subgroup (Turn K)} [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] {s D N : ℕ}
variable [μ.IsHaarMeasure]

variable {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

theorem input_ball (k : Kernel G μ D s) {b C : ℝ}
    (lo : ∀ r ∈ Ioc (0:ℝ) 1, b*r^D ≤ μ.real (ball 1 r))
    (hi : ∀ r > (0:ℝ), μ.real (ball 1 r) ≤ C*r^D)
    {R : ℝ} (hr : 1 ≤ R) (c : Turn K)
    (ν : Measure Ω) [IsFiniteMeasure ν] (P : Ω → Turn K) (pc : Continuous P)
    (supported : ∀ᵐ x ∂ν, c⁻¹*P x ∈ G)
    (small : ∀ᵐ y : G ∂μ, (∫ x, k.density ⌈R⌉₊ ((P x)⁻¹ * (c*y.val)) ∂ν) ≤ 2)
    (x : G) :
    ν.real {z | dist (P z) (c*x.val) < 1/R} * (b*radius k^D*k.c) ≤ C*(2/R)^D * 2 := by
  have pr := zero_lt_one.trans_le hr
  let N := ⌈R⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr pr
  let F := fun (z : Ω) (y : G) => k.density N ((P z)⁻¹ * (c*y.val))
  let E := {z | dist (P z) (c*x.val) < 1/R}
  let V := ball x (2/R)
  have mE : MeasurableSet E := (isOpen_lt (pc.dist continuous_const)
    continuous_const).measurableSet
  have fc : Continuous (Function.uncurry F) :=
    (k.continuous hN).comp ((pc.comp continuous_fst).inv.mul
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have fi : Integrable (Function.uncurry F) (ν.prod (μ.restrict V)) :=
    fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cap : μ.real V ≤ C*(2/R)^D :=
    (Gauge.uniform G μ x _).le.trans (hi _ (by positivity))
  refine le_trans (double_count E mE V _ fi ?_ small)
    (mul_le_mul_of_nonneg_right cap (by norm_num))
  filter_upwards [supported] with z hz
  by_cases mem : z ∈ E
  · let u : G := ⟨c⁻¹*P z,hz⟩
    have e : c*u.val = P z := mul_inv_cancel_left _ _
    have close : dist u x < 1/R := by
      have t : dist (c*u.val) (c*x.val) = dist u x := Rotor.left c _ _
      rw [e] at t
      exact t.ge.trans_lt mem
    rw [Set.indicator_of_mem mem]
    have lower := local_mass k lo hr c x u close
    rw [e] at lower
    exact lower
  rw [Set.indicator_of_notMem mem]
  exact integral_nonneg fun y => k.nonneg hN _

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! The spread constant depends only on the volume estimates and the fixed kernel family, uniformly over the scale, the coset and the input law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open Metric
variable {G : Subgroup (Turn K)} [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] {s D N : ℕ}
variable [μ.IsHaarMeasure]

theorem Kernel.window (k : Kernel G μ D s) (b : Balls G μ D)
    (Ω : Type*) [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] :
    ∃ M ≥ (1:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (c : Turn K) (ν : Measure Ω) [IsFiniteMeasure ν],
      ∀ P : Ω → Turn K, Continuous P → (∀ᵐ z ∂ν, c⁻¹ * P z ∈ G) →
      (∀ᵐ y : G ∂μ, (∫ z, k.density ⌈R⌉₊ ((P z)⁻¹*(c*y.val)) ∂ν) ≤ 2) →
      ∀ x : G, ∀ E : Set Ω, (∀ z ∈ E, dist (P z) (c*x.val) < 1/R) →
        ν.real E ≤ M/R^D := by
  obtain ⟨a,pa,C,_,lo,hi⟩ := b.extend
  let L := a * (radius k)^D * k.c
  have pl : 0 < L := mul_pos (mul_pos pa (pow_pos (radius_pos k) _)) k.pos
  let M := C*2^D*2/L
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro R hr c ν _ P pc support ok x E sub
  have pr := zero_lt_one.trans_le hr
  have bound := input_ball k lo hi hr c ν P pc support ok x
  refine (measureReal_mono (s₁ := E)
    (s₂ := {z | dist (P z) (c*x.val) < 1/R}) (fun z hz => sub z hz)).trans ?_
  refine ((le_div_iff₀ pl).mpr bound).trans ?_
  have eq : C*(2/R)^D*2/L = M/R^D := by unfold M; rw [div_pow]; ring
  rw [eq]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

theorem Kernel.spread_group (k : Kernel G μ D s) (b : Balls G μ D) :
    ∃ M ≥ (1:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (ν : Measure G) [IsFiniteMeasure ν],
      (∀ y : G, (∫ x : G, k.density ⌈R⌉₊ ((x⁻¹*y : G).val) ∂ν) ≤ 2) →
      ∀ x : G, ν.real {z : G | Whirl.frobenius z.val x.val < 1/R} ≤ M/R^D := by
  obtain ⟨M,hm,run⟩ := k.window b G
  refine ⟨M,hm,?_⟩
  intro R hr ν _ ok x
  refine run R hr 1 ν (fun z => z.val) continuous_subtype_val ?_ ?_ x _ ?_
  · exact Filter.Eventually.of_forall fun z => by simp
  · refine Filter.Eventually.of_forall ?_
    intro y
    simp only [one_mul]
    exact ok y
  intro z hz
  rw [one_mul]
  exact (dist_le _ _).trans_lt hz

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Spread on an arbitrary left coset, in the original Frobenius metric. The convolution is by independent right noise. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open Metric
variable {G : Subgroup (Turn K)} [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] {s D N : ℕ}
variable [μ.IsHaarMeasure]

variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

theorem Kernel.spread_ae (k : Kernel G μ D s) (b : Balls G μ D) :
    ∃ M ≥ (1:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (c : Turn K) (ν : Measure (Turn K)) [IsFiniteMeasure ν],
      (∀ᵐ x ∂ν, c⁻¹*x ∈ G) →
      (∀ᵐ y : G ∂μ, (∫ x, k.density ⌈R⌉₊ (x⁻¹*(c*y.val)) ∂ν) ≤ 2) →
      ∀ x : Turn K, c⁻¹*x ∈ G →
        ν.real {z | Whirl.frobenius z x < 1/R} ≤ M/R^D := by
  obtain ⟨M,hm,run⟩ := k.window b (Turn K)
  refine ⟨M,hm,?_⟩
  intro R hr c ν _ support smooth x hx
  let u : G := ⟨c⁻¹*x,hx⟩
  refine run R hr c ν id continuous_id support smooth u _ ?_
  intro z hz
  rw [show c*u.val = x from mul_inv_cancel_left _ _]
  exact (dist_le z x).trans_lt hz

theorem Kernel.spread (k : Kernel G μ D s) (b : Balls G μ D) :
    ∃ M ≥ (1:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (c : Turn K) (ν : Measure (Turn K)) [IsProbabilityMeasure ν],
      (∀ᵐ x ∂ν, c⁻¹*x ∈ G) →
      (∀ y : G, (∫ x, k.density ⌈R⌉₊ (x⁻¹*(c*y.val)) ∂ν) ≤ 2) →
      ∀ x : Turn K, c⁻¹*x ∈ G →
        ν.real {z | Whirl.frobenius z x < 1/R} ≤ M/R^D := by
  obtain ⟨M,hm,run⟩ := k.spread_ae b
  exact ⟨M,hm,fun R hr c ν _ support smooth =>
    run R hr c ν support (Filter.Eventually.of_forall smooth)⟩

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Appendix A.1. Polynomial smoothing and the unsmoothed spread bound on every left coset of a compact subgroup, with its actual dimension exponent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

variable (G : Subgroup (Turn K)) [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem kernel {s : ℕ} (hs : Gauge.dimension G + 2 < s) :
    Nonempty (Kernel G μ (Gauge.dimension G) s) :=
  exists_kernel (Gauge.balls G μ) hs

theorem polynomial_kernel [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {s : ℕ} (hs : Gauge.dimension G + 2 < s) :
    ∃ k : Kernel G μ (Gauge.dimension G) s,
      ∃ M ≥ (1:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (c : Turn K) (ν : Measure (Turn K)) [IsFiniteMeasure ν],
        (∀ᵐ x ∂ν, c⁻¹*x ∈ G) →
        (∀ᵐ y : G ∂μ, (∫ x, k.density ⌈R⌉₊ (x⁻¹*(c*y.val)) ∂ν) ≤ 2) →
        ∀ x : Turn K, c⁻¹*x ∈ G →
          ν.real {z | Whirl.frobenius z x < 1/R} ≤ M/R^(Gauge.dimension G) := by
  obtain ⟨k⟩ := kernel G μ hs
  exact ⟨k,k.spread_ae (Gauge.balls G μ)⟩

end Glow
end CutOverlaps.Dictionary.MetricCode
end
