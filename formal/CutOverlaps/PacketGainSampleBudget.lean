import CutOverlaps.PacketGainSampleOuter

/-! A single clock choice simultaneously covers all row lengths.
The number s of markers and their spellings are independent of
the large row index. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter
namespace Stage


variable {s : ℕ} [NeZero s] {θ τ : ℝ} {f g : σ}
    {p : ℕ → LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (valid : ∀ n, G.family.system.Target n (p n))
    (marks : Fin s → Piece G)


variable (f g) {F N : ℕ}


theorem single_budget (pos : 0 < θ) (small : θ < 1/2)
    (len : 2+4 ≤ N) (mass : θ+letterCost G ≤ N)
    (test : ∀ᶠ n : ℕ in atTop, OneTests G analytic (anchor G f (portion (θ/4) n)) marks n 2 F θ) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      let j := portion (θ/4) n
      let q := (simple G f g marks j).draw analytic h (valid n) hn
      Clock.Prepared G q f g N n j j ∧ ∀ {l : ℕ} (P : Word q.A l → ℕ),
        Clock.report q P (F*l*n) → Clock.FromRight q id P (θ*l*n) := by
  filter_upwards [test,stamp_small (show 0 < θ/4 by positivity)] with n good cost
  intro hn j q
  have size : j ≤ n := portion_le (by linarith only [small]) _
  have count : count (Clock.Dial j j) ≤ θ/4*n := (dial_count size size).trans cost
  refine ⟨single_prepared f g _ marks analytic h (valid n) hn good count (by omega)
    len mass,?_⟩
  intro l P report
  exact (good (Clock.dialLaw j j) (Clock.dial G f g j j) count
    (one_length f g size) h (valid n) hn).2.2 P report

end Stage
end DistinctPressure.PacketGain
