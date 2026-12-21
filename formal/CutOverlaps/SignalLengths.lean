import CutOverlaps.SignalSlopes

/-! The cut estimate is valid simultaneously at the two
lengths in the reading comparison. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Signal

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (p : Process A) {β a t C : ℝ}

theorem short_exterior (pos : 0 < β) :
    Tendsto (fun n : ℕ => (exteriorInfo p (n+linearLevel β n)+exteriorInfo p (linearLevel β n)) / n)
      atTop (𝓝 0) := by
  have big : Tendsto (fun n => n+linearLevel β n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (linearLevel β n)) tendsto_id
  have cap : ∀ᶠ n : ℕ in atTop, (linearLevel β n:ℝ) ≤ (β+1)*n := by
    filter_upwards [eventually_ge_atTop 1] with n large
    have one : (1:ℝ) ≤ n := by exact_mod_cast large
    linarith only [Signal.upper pos.le n,one]
  have both : ∀ᶠ n : ℕ in atTop, ((n+linearLevel β n:ℕ):ℝ) ≤ (β+2)*n := by
    filter_upwards [cap] with n h
    rw [Nat.cast_add]
    linarith only [h]
  have limit := (error_at_length (out p) big both (exteriorInfo_nonneg p)).add
    (error_at_length (out p) (diverge pos) cap (exteriorInfo_nonneg p))
  simpa only [←add_div,add_zero] using limit

theorem fits (pos : 0 < β) (nn : 0 ≤ a) (room : β*a < t) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (linearLevel β n:ℝ)*a+C ≤ linearLevel t n := by
  filter_upwards [line room (a+C)] with n le
  linarith only [le,mul_le_mul_of_nonneg_right (Signal.upper pos.le n) nn,lower t n]

end CutOverlaps.Signal

namespace CutOverlaps.Phase.Presentation
open Components Cells Signal

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem approaching {c : ℝ} (lt : c < s.projectionEntropy p) :
    ∃ a : ℝ, 0 < a ∧ a < s.lyapunov p ∧
      ∀ᶠ n : ℕ in atTop, c*n ≤ entropyOf p (s.coding.cell 0 (linearLevel a n)) := by
  obtain ⟨a,pos,below,near⟩ := grid_slope (s.lyapunov_positive d live sub p)
    (s.projection_bounds p).1 lt
  refine ⟨a,pos,below,?_⟩
  rcases le_or_gt c 0 with neg | high
  · exact Eventually.of_forall fun n => (mul_nonpos_of_nonpos_of_nonneg neg
      (Nat.cast_nonneg _)).trans (entropy_nonneg _ MeasurableSet.univ _ _)
  filter_upwards [(diverge pos).eventually (s.grid_lower d live sub p near)] with n highGrid
  refine le_trans ?_ highGrid
  have pay := mul_le_mul_of_nonneg_left (Signal.lower a n) (div_pos high pos).le
  rwa [←mul_assoc,div_mul_cancel₀ _ pos.ne'] at pay

end CutOverlaps.Phase.Presentation
