import CutOverlaps.SmoothingCommutators
import CutOverlaps.SmoothingCosets
import CutOverlaps.SmoothingPowers
import CutOverlaps.SmoothingRecovery

/-! The algebraic commutator group of the identity component supplies all geometric and analytic hypotheses. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Appendix

variable {K : Type*} [Fintype K]

theorem normalizes (G : Subgroup (Turn K)) [CompactSpace G] :
    G ≤ Subgroup.normalizer ((⁅component G,component G⁆ : Subgroup (Turn K)) : Set (Turn K)) := by
  have normal := (Derived.actual G).2.2.1
  intro g hg x
  constructor
  · exact normal g hg x
  intro hx
  simpa [mul_assoc] using normal g⁻¹ (G.inv_mem hg) _ hx

theorem finite (G H : Subgroup (Turn K)) [CompactSpace G]
    (eq : H = ⁅component G,component G⁆)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    Port.FiniteEstimates μ := by
  rw [←Derived.exact_derived G] at eq
  subst H
  exact Cascade.derived_estimate G μ
end Appendix
end CutOverlaps.Dictionary.MetricCode
end

/-! An estimate at unit Lipschitz scale absorbs any bounded range of Lipschitz constants. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Appendix

variable {K : Type*} [Fintype K]

open Port
variable {G : Subgroup (Turn K)} [MeasurableSpace G] {μ : Measure G}
    [MeasurableSpace (Turn K)] {c : Turn K} {ν : Measure (Turn K)}
    {R C B η : ℝ} {n D s k : ℕ}

theorem rescale (large : 1 ≤ B) (bound : C*R^n ≤ B)
    (h : Close μ c ν R 1 (η/B) 0) : Close μ c ν R C η n := by
  have pos : 0 < B := zero_lt_one.trans_le large
  refine ⟨h.1,?_⟩
  intro F unit lip
  have small : (∫ g : G, |F (c*g.val) / B| ∂μ) ≤ 1 := by
    simp only [abs_div,abs_of_pos pos,integral_div]
    exact (div_le_one pos).mpr (unit.trans large)
  have regular (x y : Turn K) :
      |F x/B-F y/B| ≤ (1:ℝ)*R^0 * dist x y := by
    rw [← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,pow_zero,mul_one,one_mul,mul_comm _ B]
    exact (lip x y).trans (mul_le_mul_of_nonneg_right bound dist_nonneg)
  have e := h.2 (fun x => F x/B) small regular
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos pos] at e
  exact (div_le_div_iff_of_pos_right pos).mp e

theorem lower_degree {m : ℕ} (h : Close μ c ν R C η n) (hR : 1 ≤ R)
    (hc : 0 ≤ C) (le : m ≤ n) : Close μ c ν R C η m := by
  refine ⟨h.1,fun F unit lip => h.2 F unit fun x y => (lip x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR le) hc) dist_nonneg
end Appendix
end CutOverlaps.Dictionary.MetricCode
end

/-! The scale threshold is independent of both the requested accuracy and the polynomial growth of the test. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Appendix

variable {K : Type*} [Fintype K]

open Port
variable {G : Subgroup (Turn K)} [MeasurableSpace G] {μ : Measure G}
    [MeasurableSpace (Turn K)] {c : Turn K} {ν : Measure (Turn K)}
    {R C B η : ℝ} {n D s k : ℕ}
variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace (Turn K)] {M : ℝ}

def Tests (μ : Measure G) (D : ℕ) (M C R η : ℝ) (n k : ℕ) : Prop :=
  ∀ (b : Fin k → Bool) (a : Fin k → Turn K) (d : Turn K) (c : Fin k → Turn K),
    (∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K))) →
    d ∈ Subgroup.normalizer (G : Set (Turn K)) →
    (∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K))) →
    ∀ (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, Spread G (c i) (ν i) R M D) →
      Close μ (combine b a d c) (mixed b a d ν) R C η n

theorem tests (balls : Glow.Balls G μ D) (mix : Port.FiniteEstimates μ) (hm : 1 ≤ M) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ C : ℝ, 0 < C → ∀ n : ℕ, ∀ η : ℝ, 0 < η →
      ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, l ≤ k → Tests μ D M C R η n k := by
  obtain ⟨R₀,big,first⟩ := cosets balls mix hm zero_lt_one 0
  refine ⟨R₀,big,?_⟩
  intro C hc n η pe
  obtain ⟨R₁,_,second⟩ := cosets balls mix hm hc n
  let B := max 1 (C*R₁^n)
  have large : 1 ≤ B := le_max_left _ _
  obtain ⟨l,u⟩ := first (η/B) (div_pos pe (zero_lt_one.trans_le large))
  obtain ⟨m,v⟩ := second η pe
  refine ⟨max l m,?_⟩
  intro R hR k hk
  obtain ⟨hl,hk⟩ := max_le_iff.mp hk
  rcases le_total R₁ R with h|h
  · exact v R h k hk
  have bound : C*R^n ≤ B := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (big.trans hR)) h n) hc.le).trans (le_max_right _ _)
  intro b a d c ha hd hc ν _ wide
  exact rescale large bound (u R hR k hl b a d c ha hd hc ν wide)
end Appendix
end CutOverlaps.Dictionary.MetricCode
end

/-! One length bound works simultaneously at every gain in a prescribed compact interval. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Appendix

variable {K : Type*} [Fintype K]

open Port
variable {G : Subgroup (Turn K)} [MeasurableSpace G] {μ : Measure G}
    [MeasurableSpace (Turn K)] {c : Turn K} {ν : Measure (Turn K)}
    {R C B η : ℝ} {n D s k : ℕ}
variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace (Turn K)] {M : ℝ}

theorem band (ζ : Glow.Kernel G μ D s) {M₀ : ℝ} (one : Recovers ζ M₀)
    (balls : Glow.Balls G μ D) (mix : Port.FiniteEstimates μ) (hm : 1 ≤ M) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ E : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
      ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, l ≤ k →
        ∀ e ∈ Icc (0:ℝ) E, Products ζ M₀ (R^e) M R η k := by
  obtain ⟨R₀,big,plan⟩ := tests balls mix hm
  refine ⟨R₀,big,?_⟩
  intro E η pe half
  have pc : 0 < ζ.C := zero_lt_one.trans_le ζ.big
  have pos : 0 < ζ.C*2^(D+1) := by positivity
  obtain ⟨l,run⟩ := plan _ pos (⌈E⌉₊*(D+1)) η pe
  refine ⟨l,?_⟩
  intro R hR k hk e he b a d c ha hd hc ν _ wide
  have deg : ⌈e⌉₊ * (D+1) ≤ ⌈E⌉₊ * (D+1) :=
    Nat.mul_le_mul_right _ (Nat.ceil_mono he.2)
  have estimate := run R hR k hk b a d c ha hd hc ν wide
  exact finish ζ one (big.trans hR) he.1 half (lower_degree estimate (big.trans hR) pos.le deg)
end Appendix
end CutOverlaps.Dictionary.MetricCode
end

/-! A single polynomial kernel and recovery constant for both appendix lemmas, on the algebraic commutator subgroup. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Appendix

variable {K : Type*} [Fintype K]

open Port
variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

/-- One kernel works for all the target scales. The starting radius precedes
even the choice of exponent. The output law and the density bounds in
`Port.Result` concern the same word law. Use `normalizes` for the ambient
factors, `Products.ordered` for a prescribed order, and `Products.words`
for independent word laws conditioned on their labels. -/
theorem smoothing (G H : Subgroup (Turn K)) [CompactSpace G]
    (eq : H = ⁅component G,component G⁆)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] {s : ℕ} (hs : Gauge.dimension H + 2 < s) :
    ∃ ζ : Glow.Kernel H μ (Gauge.dimension H) s, ∃ M₀ ≥ (1:ℝ),
      (∀ R : ℝ, 1 ≤ R → ∀ (c : Turn K) (ν : Measure (Turn K)) [IsFiniteMeasure ν],
        (∀ᵐ x ∂ν, c⁻¹*x ∈ H) →
        noise ζ ⌈R⌉₊ ν ≤ (2:ℝ≥0∞) • translate μ c →
        ∀ x : Turn K, c⁻¹*x ∈ H →
          ν.real {z | Whirl.frobenius z x < 1/R} ≤ M₀/R^(Gauge.dimension H)) ∧
      ∀ M : ℝ, 1 ≤ M → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ E : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
        ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, l ≤ k →
          ∀ e ∈ Icc (0:ℝ) E, Products ζ M₀ (R^e) M R η k := by
  letI : CompactSpace H := by rw [eq]; exact (Derived.actual G).1
  have balls := Gauge.balls H μ
  obtain ⟨ζ⟩ := Glow.kernel H μ hs
  obtain ⟨A,ha,law⟩ := ζ.noise_spread balls
  obtain ⟨B,_,bound⟩ := Port.recover ζ balls
  have one : Recovers ζ (max A B) := by
    intro S hS c ν _ support cap x hx
    exact (bound S hS c ν support cap x hx).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hS) _))
  refine ⟨ζ,max A B,ha.trans (le_max_left _ _),?_,fun _ hm =>
    band ζ one balls (finite G H eq μ) hm⟩
  intro R hR c ν _ support cap x hx
  exact (law R hR c ν support cap x hx).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hR) _))
end Appendix
end CutOverlaps.Dictionary.MetricCode
end
