import CutOverlaps.ClockPacketVectorPrice

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {d u k L : ℕ}
    {P Q R : Cells Ω} {g : Ω → Fin d → ℝ}

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {O : Cells Ω}
    {T : Set Ω} {β θ : ℝ} {b a v : ℕ}

def Distinguishes (μ : Measure Ω) [IsProbabilityMeasure μ] (O P Q : Cells Ω)
    (T : Set Ω) (g : Ω → Fin d → ℝ) (L : ℕ) (β : ℝ) :=
  ∀ x ∈ T, ∀ y ∈ P.atPoint x, 0 < μ.real (Q.atPoint x) → 0 < μ.real (Q.atPoint y) →
    ∀ i, period L < |g x i - g y i| →
      ∃ f, O.Known f ∧ (∀ z, f z ∈ Icc 0 1) ∧
        β ≤ Step.mean μ (Q.atPoint y) f - Step.mean μ (Q.atPoint x) f

theorem Distinguishes.stable (test : Distinguishes μ O P Q T g L β)
    (r : Q.refines P) (hb : 0 < β) (ub : β ≤ 1)
    (x) (hx : x ∈ T ∩ light μ O P Q β)
    (y) (hy : y ∈ T ∩ light μ O P Q β) (same : y ∈ P.atPoint x) (i) :
    |g x i - g y i| ≤ period L := by
  by_contra! bad
  obtain ⟨f,known,unit,bound⟩ := test x hx.1 y same
    (light_mass r hx.2) (light_mass r hy.2) i bad
  exact bound.not_gt (light_pair r hb ub hx.2 hy.2 same known unit)

def baseCost (d k a : ℕ) (θ : ℝ) := ((a:ℝ)+2)*d + 1 + θ*((k:ℝ)+2)*d

def multiplier (d k : ℕ) (β : ℝ) := (((k:ℝ)+2)*d) / Step.reward 1 β

theorem multiplier_nn (d k : ℕ) (p : 0 < β) : 0 ≤ multiplier d k β :=
  div_nonneg (by positivity) (Step.reward_pos one_pos p).le

theorem Distinguishes.cost (test : Distinguishes μ O P Q T g (v+b) β)
    (read : Inspect P Q g (v+(b+a))) (hb : 0 < β) (ub : β ≤ 1)
    (mT : MeasurableSet T) (bad : μ.real Tᶜ ≤ θ)
    (wide : ∀ x y, y ∈ P.atPoint x → ∀ i, |g x i - g y i| ≤ period v) :
    entropy μ univ Q P ≤ baseCost d (b+a) a θ +
      multiplier d (b+a) β * cmi μ Q O P := by
  let B := light μ O P Q β
  have few : μ.real Bᶜ ≤ cmi μ Q O P / Step.reward 1 β :=
    (le_div_iff₀ (Step.reward_pos one_pos hb)).mpr (by
      rw [mul_comm]; exact pay_heavy μ O read.finer β)
  have mass : μ.real (T ∩ B)ᶜ ≤ θ + cmi μ Q O P / Step.reward 1 β := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add bad few)
  refine (read.except μ (Nat.add_assoc _ _ _).symm (mT.inter (light_meas μ O read.finer β))
    wide (test.stable read.finer hb ub)).trans ?_
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right mass (by positivity))))
  unfold baseCost multiplier
  exact le_of_eq (by ring)

end DistinctPressure.PacketGain.Clock
