import SliceOscillations.Weyl.Anchor

/-! Two late starts can be chosen independently. The second record is
allowed to approach the zero section over any prescribed return angle. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Pairing

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Distribution

theorem align {p : Space} {z : Torus} {δ : ℝ} (m : Tracks.zero z ∈ hull p.1 p.2)
    (d : 0 < δ) {n s : ℕ} {b : ℝ} (a : b < Weyl.Windows.mean p MaxPair.square s n) (K : ℕ) :
    ∃ k ≥ K, dist (turn (s+k) p.1) z < δ ∧ b < Differences.gap p.2 k s n := by
  obtain ⟨r,t,u⟩ := Limits.extract m
  have e := ((Anchor.continuous n (move s p)).tendsto (Tracks.zero z)).comp u
  rw [Anchor.square] at e
  have f := (continuous_fst.tendsto (Tracks.zero z)).comp u
  obtain ⟨i,g,j,w⟩ := ((t.eventually (eventually_ge_atTop (s+K))).and
    (((Metric.tendsto_nhds.mp f) δ d).and (e.eventually (lt_mem_nhds a)))).exists
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show s ≤ r i by omega)
  have v : dist (turn (r i) p.1) z < δ := j
  have q : b < Anchor.pair n (move s p) (move (r i) p) := w
  rw [hk,Anchor.difference] at q
  rw [hk] at v
  exact ⟨k,by omega,v,q⟩

theorem realize {x : Torus} {y : ℝ} (h : Paths.Main.Good x y) {n : ℕ} (q : 0 < n)
    {b : ℝ} (a : b < MaxPair.moment) {δ : ℝ} (d : 0 < δ) (z : Torus) (L K : ℕ) :
    ∃ s ≥ L, ∃ k ≥ K, dist (k • Rotation.shift) z < δ ∧
      b < Differences.gap (CountLaw.sample (e x) y) k s n := by
  obtain ⟨s,u,v⟩ := Anchor.upper h a q L
  let p := Optimal.start x y
  have m : Tracks.zero (turn s x + z) ∈ hull p.1 p.2 :=
    Minimal.zero_inside h.1 h.2 (mem_range_self _)
  obtain ⟨k,t,r,b'⟩ := align m d v K
  refine ⟨s,u,k,t,?_,b'⟩
  change dist (turn (s+k) x) (turn s x + z) < δ at r
  rw [← turn_add,turn,dist_add_left] at r
  exact r

end SliceOscillations.Weyl.Pairing
