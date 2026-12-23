import CutOverlaps.HistoryRealProjectiveSlope

/-! One distortion constant compares the exact level sums.
Repeated original letters and coincident longer products have
already been removed separately in both representations. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

namespace Bridge
variable (b : Bridge G)

open PacketGain Components
variable [Fintype A] [Nonempty A] {s : ℝ}

def flatten (a : ↥(level b.F n)) : LipEnd unitInterval := (b.down a.property).choose

theorem flat (a : ↥(level b.F n)) :
    b.flatten a ∈ G.family.system.maps n ∧ b.Match a.val (b.flatten a) :=
  (b.down a.property).choose_spec

theorem matched (c : Core b.F (copy K)) (n : ℕ) (φ : LipEnd unitInterval → ℝ) :
    ∑ g ∈ G.family.system.maps n, φ g = ∑ a ∈ (level b.F n).attach, φ (b.flatten a) := by
  symm
  apply Finset.sum_bij (fun a _ => b.flatten a)
  · exact fun a _ => (b.flat a).1
  · intro a _ d _ eq
    apply Subtype.ext
    exact b.unique_left c a.property d.property (b.flat a).2 (eq.symm ▸ (b.flat d).2)
  · intro g hg
    obtain ⟨a,ha,matchup⟩ := b.up hg
    exact ⟨⟨a,ha⟩,Finset.mem_attach _ _,b.unique_right (b.flat ⟨a,ha⟩).2 matchup⟩
  exact fun _ _ => rfl

theorem ratio (c : Core b.F (copy K)) (D : Distortion.Data G.map Line.segment)
    (hs : 0 ≤ s) (n : ℕ) :
    Z (copy K) b.F s n ≤ G.family.system.Z s n ∧
    G.family.system.Z s n ≤ D.maximum^s * Z (copy K) b.F s n := by
  unfold Z Pressure.System.Z Pressure.part
  rw [b.matched c n,←Finset.sum_attach (level b.F n),Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    exact Real.rpow_le_rpow (c.pos a.property).le
      (b.compare c D a.property (b.flat a).1 (b.flat a).2).1 hs
  apply Finset.sum_le_sum
  intro a _
  exact (Real.rpow_le_rpow (G.family.system.scale_pos (b.flat a).1).le
    (b.compare c D a.property (b.flat a).1 (b.flat a).2).2 hs).trans_eq
      (Real.mul_rpow (zero_le_one.trans D.large) (c.pos a.property).le)

end Bridge

end CutOverlaps.History.Sets.IntervalCase
