import CutOverlaps.PassageSpeed
import CutOverlaps.SmoothingUniformity

/-! The speed estimate in two-point operator distance, with the target dimension as parameter. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Resolution

variable {K : Type*} [Fintype K] {H : Subgroup (Turn K)}

theorem lipschitz [CompactSpace H] [PreconnectedSpace H]
    (discrete : ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, Center.central H U → dist U 1 < ε → U = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ ρ : H →* Turn (Fin j), Continuous ρ →
      ∀ x y : H, dist (ρ x) (ρ y) ≤ C*((j:ℝ)+1)^10 * dist x y := by
  obtain ⟨C,pos,speed⟩ := Speed.polynomial discrete
  refine ⟨C,pos,?_⟩
  intro j ρ cont x y
  have h := speed j j le_rfl ρ cont (x*y⁻¹)
  have d : dist (x*y⁻¹) 1 = dist x y := by
    simpa only [mul_inv_cancel] using Rotor.right y.val⁻¹ x.val y.val
  have e : Rotor.step (ρ (x*y⁻¹)) = dist (ρ x) (ρ y) := by
    rw [map_mul,map_inv]
    simpa only [mul_inv_cancel] using Rotor.right (ρ y)⁻¹ (ρ x) (ρ y)
  rwa [d,e] at h

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! Real powers, with a Frobenius Lipschitz condition only on the output coset. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Resolution

variable {K : Type*} [Fintype K]

open Port
variable {G : Subgroup (Turn K)} [MeasurableSpace G] {μ : Measure G}
    [MeasurableSpace (Turn K)] {c : Turn K} {ν : Measure (Turn K)}
    {R C B η : ℝ} {n D s k : ℕ}
variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace (Turn K)] {M : ℝ}

def Local (μ : Measure G) (c : Turn K) (ν : Measure (Turn K))
    (R C η p : ℝ) : Prop :=
  (∀ᵐ x ∂ν, c⁻¹*x ∈ G) ∧
  ∀ F : Turn K → ℝ, (∫ g : G, |F (c*g.val)| ∂μ) ≤ 1 →
    (∀ x, c⁻¹*x ∈ G → ∀ y, c⁻¹*y ∈ G →
      |F x-F y| ≤ C*R^p * Whirl.frobenius x y) →
    |(∫ x, F x ∂ν) - ∫ g : G, F (c*g.val) ∂μ| ≤ η

omit [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace (Turn K)] in
theorem restrict {p : ℝ} (hc : 0 ≤ C) (hR : 1 ≤ R) (hp : p ≤ n)
    (close : Close μ c ν R ((C+1)*Glow.width K) η n) :
    Local μ c ν R C η p := by
  refine ⟨close.1,?_⟩
  intro F unit lip
  have hr := zero_le_one.trans hR
  have pos := Glow.width_pos (K := K)
  let L : NNReal := ⟨(C+1)*Glow.width K * R^n, by positivity⟩
  have hl : LipschitzOnWith L F {x | c⁻¹*x ∈ G} := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq]
    have size : R^p ≤ R^n := (Real.rpow_le_rpow_of_exponent_le hR hp).trans_eq
      (Real.rpow_natCast R n)
    refine (lip x hx y hy).trans ?_
    calc
      _ ≤ ((C+1) * R^n) * (Glow.width K * dist x y) := by
        apply mul_le_mul _ (Glow.width_cost _ _) _ (by positivity)
        · exact mul_le_mul (by linarith) size (by positivity) (by positivity)
        · exact by unfold Whirl.frobenius; positivity
      _ = _ := by change _ = (C+1)*Glow.width K * R^n * dist x y; ring
  obtain ⟨g,reg,agrees⟩ := hl.extend_real
  have eq : (fun z : G => F (c*z.val)) = (fun z : G => g (c*z.val)) := by
    funext z
    exact agrees (show c⁻¹*(c*z.val) ∈ G by simpa only [inv_mul_cancel_left] using z.property)
  have out : F =ᵐ[ν] g := close.1.mono fun _ h => agrees h
  rw [integral_congr_ae out, eq]
  have integral : (∫ z : G, |g (c*z.val)| ∂μ) ≤ 1 := by
    simpa only [← congrFun eq] using unit
  exact close.2 g integral fun x y => by
    rw [← Real.dist_eq]
    exact lipschitzWith_iff_dist_le_mul.mp reg x y

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! One scale threshold before both the Lipschitz degree and the accuracy. All real degrees up to a prescribed ceiling work at the same length. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Resolution

variable {K : Type*} [Fintype K]

open Port
variable {G : Subgroup (Turn K)} [MeasurableSpace G] {μ : Measure G}
    [MeasurableSpace (Turn K)] {c : Turn K} {ν : Measure (Turn K)}
    {R C B η : ℝ} {n D s k : ℕ}
variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace (Turn K)] {M : ℝ}

omit [CompactSpace G] in
theorem polynomial (A : Subgroup (Turn K)) [CompactSpace A]
    (eq : G = ⁅component A,component A⁆) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (hm : 1 ≤ M) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ C : ℝ, 0 ≤ C → ∀ P : ℝ, ∀ η : ℝ, 0 < η →
    ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, l ≤ k →
    ∀ (b : Fin k → Bool) (a : Fin k → Turn K) (d : Turn K) (c : Fin k → Turn K),
      (∀ i, a i ∈ A) → d ∈ A → (∀ i, c i ∈ A) →
      ∀ (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)],
        (∀ i, Spread G (c i) (ν i) R M (Gauge.dimension G)) →
        ∀ p : ℝ, p ≤ P → Local μ (combine b a d c) (mixed b a d ν) R C η p := by
  letI : CompactSpace G := by rw [eq]; exact (Derived.actual A).1
  obtain ⟨R₀,big,plan⟩ := Appendix.tests (Gauge.balls G μ) (Appendix.finite A G eq μ) hm
  have norm : A ≤ Subgroup.normalizer (G : Set (Turn K)) := by
    rw [eq]
    exact Appendix.normalizes A
  refine ⟨R₀,big,?_⟩
  intro C hc P η pe
  obtain ⟨l,hl⟩ := plan ((C+1)*Glow.width K) (mul_pos (by linarith) Glow.width_pos)
    ⌈P⌉₊ η pe
  refine ⟨l,?_⟩
  intro R hR k hk b a d c ha hd hrep ν _ wide p hp
  exact restrict hc (big.trans hR) (hp.trans (Nat.le_ceil P))
    (hl R hR k hk b a d c (fun i => norm (ha i)) (norm hd) (fun i => norm (hrep i)) ν wide)

end Resolution
end CutOverlaps.Dictionary.MetricCode
end
