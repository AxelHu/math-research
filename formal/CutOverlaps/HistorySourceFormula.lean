import CutOverlaps.HistorySourceExponent
import CutOverlaps.HistorySourceRate
import CutOverlaps.DomainResult

/-! The raw open-domain conclusion uses all prefix lengths, equality
of maps on the whole original domain, the original one-step exponent
and the pushforward of the original source. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def SourceConclusion (Δ : Set ℂ) (φ : A → ℂ → ℂ) (p : Process A) (d : ℝ) : Prop :=
  ∀ o ∈ Δ,
    (∀ z ∈ Δ, ∀ w, Tendsto (fun n : ℕ => composeMaps φ n w z) atTop
      (𝓝 (codingPoint φ o w))) ∧
    Measurable (codingPoint φ o) ∧
    (∀ w, codingPoint φ o w ∈ Δ) ∧
    0 < originalExponent φ o p ∧
    ∃ R : ℝ, Tendsto (fun n : ℕ => entropyOf p (originalLabel φ Δ n) / (n:ℝ))
      atTop (𝓝 R) ∧
      Ball.Hausdorff (p.law.map (codingPoint φ o)) (min d (R / originalExponent φ o p))

theorem source_formula {D : Type*} [Fintype D]
    (family : RealMultipliers.OpenFamily Δ φ)
    (compact : IsCompact K) (sub : K ⊆ Δ) (inner : (interior K).Nonempty)
    (pos : 0 < L) (r : Realized (product φ : Word A L → ℂ → ℂ) K D)
    (p : Process A) (d : ℝ) (formula : r.Formula (p.blocked L) d) :
    SourceConclusion Δ φ p d := by
  intro o ho
  have large : 0 < (L : ℝ) := by exact_mod_cast pos
  have lyap := grouped_exponent r family sub pos ho compact p
  have positive := formula.1
  rw [lyap] at positive
  refine ⟨?_,coding_measurable r family sub pos ho,
    fun w => sub (coding_mem r family sub pos ho w),pos_of_mul_pos_right positive large.le,
    rateOf (domainLetter family) p,domain_rate family p,?_⟩
  · intro z hz w
    rw [grouped_point r family sub pos ho]
    exact grouped_limit r family sub pos hz w
  have hd := formula.2.2.2.2.2.2.2.2.2
  rw [grouped_rate r family sub inner pos p,lyap,grouped_image r family sub pos ho,
    mul_div_mul_left _ _ large.ne'] at hd
  exact hd

end CutOverlaps.History
