import CutOverlaps.PacketGainReuseClock

/-! The scale and subsequence are fixed before the experimental
alphabet, the internal marker choices and the reporting depth. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter Clock

variable (G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (o : Source K) {b : ℝ} {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Target n (p n))

def CheapAt (b : ℝ) (p : ℕ → LipEnd unitInterval → ℝ)
    (n c C : ℕ) (d : Piece G) (θ : ℝ) : Prop :=
  let m := o.data.copies b n
  ∀ (q : Source K) (u : q.A → Scale.Support G.family.system n)
      (π : q.A → Word o.A m) {B : Type} (g : q.A → B),
    Frame G o q d.value u π g →
    (∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law G.family.system n (p n) x) →
    MeasurePreserving π q.ν (Clock.row o m) →
    LowCost q (threeLabel G analytic o q d.value u π g c) (C*n) (2*θ*n)

include valid in
theorem choose_cheap (hb : 0 < b) (d : ℕ → Piece G) (start : ℕ)
    {θ : ℝ} (pos : 0 < θ) :
    ∃ c ≥ start, ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ i, 0 < j i) ∧
      ∀ C : ℕ, ∀ᶠ i in atTop, CheapAt G analytic o b p (j i) c C (d (j i)) θ := by
  have grows : Tendsto Nat.succ atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  obtain ⟨c,large,j,mono,cheap⟩ := stable_clock G analytic Nat.succ
    (fun i => (d (i+1)).length) grows (fun i => (d (i+1)).value) o hb valid start
    (δ := 2*θ) (by positivity)
  exact ⟨c,large,fun i => j i + 1,fun _ _ lt => Nat.succ_lt_succ (mono lt),
    fun _ => Nat.succ_pos _,cheap⟩

namespace ThreeSegment
variable {G o} (s : ThreeSegment G) (r : Original G o)
    (h : Invariant G K) (hn : 0 < n) (hb : 0 < b)

def suffix : Piece G := ⟨s.k,s.d⟩

theorem cheap {C : ℕ} {θ : ℝ}
    (ok : CheapAt G analytic o b p n c C s.suffix θ) :
    let hm := copies_positive o hb hn
    LowCost (s.draw r analytic h (valid n) hn hm)
      (s.packetLabel r analytic h (valid n) hn hm c) (C*n) (2*θ*n) := by
  let hm := copies_positive o hb hn
  exact ok _ _ _ _ (s.frame r analytic h (valid n) hn hm)
    (s.law_target r analytic h (valid n) hn hm) (s.prior_row r analytic h (valid n) hn hm)

end ThreeSegment
end DistinctPressure.PacketGain
