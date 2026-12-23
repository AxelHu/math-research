import CutOverlaps.PlaceSelectMidMiddle

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ

variable (d : Disks.Ground F K D I V i r) {b : ℝ} {O G E R L V₀ B₀ : ℕ}

/-- Only the target alphabet, number of refinements, length of the
fixed intervening word and a lower dimension bound enter the first stop.
Neither the gate parameters nor the later separated alphabet are used. -/
theorem first_stop (floor : 0 < α) (M J R : ℕ) :
    ∃ V₀ B₀ : ℕ, 0 < V₀ ∧ 0 < B₀ ∧
      ∀ b : ℝ, α ≤ b → b ≤ 2 → ∀ p : Split.Sep d b, ∀ᶠ n : ℕ in atTop,
        ∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
          (ρ : Measure Y) [IsProbabilityMeasure ρ] (P : Y → List A),
          (∀ y, (P y).length ≤ R*n) →
          (∀ z : Y × (p.restart n B₀).X,
            Locate.attr φ (P z.1 ++ (p.restart n B₀).word z.2) ≤
              period (V₀*n+(roof J+1)*n)) ∧
          Locate.Power (ρ.prod (p.restart n B₀).ν)
            (fun y => run (P y.1 ++ (p.restart n B₀).word y.2) 0)
            (V₀*n) (period ((3*M+roof J+1)*n)) := by
  obtain ⟨V₁,big⟩ := exists_nat_gt (((3*M+roof J+5:ℕ):ℝ)/α)
  let V₀ := d.P*R+V₁+2
  let B₀ := V₀+(roof J+1)
  have lo : 0 < V₀ := by unfold V₀; omega
  refine ⟨V₀,B₀,lo,by unfold B₀; omega,?_⟩
  intro b pos small p
  have large := ((div_le_iff₀' floor).mp big.le).trans
    (mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg V₁))
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop d.data.maximum),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (Split.tax d+B₀*(p.extra+Split.tax d)+1))] with n hn h₁ h₂
  intro Y _ _ _ ρ _ P short
  exact ⟨fun z => right_thin p (P z.1) z.2 le_rfl,
    right_power p P ρ hn h₁ short le_rfl
      (by unfold B₀ V₀; omega) (floor.le.trans pos) small h₂ large⟩

end Mid

end CutOverlaps.History.Sets
