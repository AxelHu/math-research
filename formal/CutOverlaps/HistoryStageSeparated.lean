import CutOverlaps.HistoryStageSingle
import CutOverlaps.PacketGainMetric

/-! A separation assumption on the unpadded products suffices.
Only the identity theorem is used to cancel their common suffix. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}

/-- The case of uniform exponential separation at equal lengths.
Allowing finitely many exceptional lengths does not change it. -/
def Separated (G : Generators σ) (E : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ u v : Scale.Support G.family.system n,
    (∀ z : unitInterval, dist (u.val • z) (v.val • z) ≤ period (E*n)) → u = v

theorem padded (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (sep : Separated G E) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Piece G, n+a.length ≤ b*n →
      stable a (fun u : Scale.Support G.family.system n => ⟨n,u⟩) id (E*b*n) := by
  obtain ⟨N,h⟩ := eventually_atTop.1 sep
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a short u v close
  have le : E*(n+a.length) ≤ E*b*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ short
  have eq := h (n+a.length) (hn.trans (Nat.le_add_right _ _))
    (stitch u a.value) (stitch v a.value)
    (fun z => (close z).trans (Jet.anti le))
  exact Subtype.ext ((cancel_inner G analytic u.property v.property
    (G.family.system.scale_pos a.value.property)).mp (congrArg Subtype.val eq))

theorem many {δ : ℝ} (pos : 0 < δ) (c : ℝ) :
    ∀ᶠ s : ℕ in atTop, 0 < s ∧ c / s ≤ δ := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c/δ))] with s hs he
  refine ⟨hs,(div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp he

theorem negligible {δ : ℝ} (pos : 0 < δ) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c ≤ δ*m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c/δ))] with m he
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp he

end CutOverlaps.History.Cylinder
