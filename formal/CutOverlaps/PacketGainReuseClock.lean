import CutOverlaps.PacketGainReuseAssemble
import CutOverlaps.ClockPacketTransfer

/-! The two remaining clock tests suffice. Recover the base label
at the prescribed first observation and the full single-segment
record at a linear observation, without assuming a posterior bound. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter Clock

variable {L : ℕ → Type}

def RowChecks (q : ℕ → Source K) (N : ℕ → ℕ) (lab : ∀ i, (q i).A → L i)
    (r τ : ℝ) : Prop :=
  ∃ (w : ℕ → ℕ) (C : ℕ), Rows q N w C (τ/5) ∧
    ∀ l : ℕ, 0 < l → ∀ᶠ i in atTop, ∀ R : Word (q i).A l → ℕ,
      report (q i) R (C*l*N i) → FromRight (q i) (lab i) R ((r+τ/5)*l*N i)

theorem RowChecks.conclusion {q : ℕ → Source K} {N : ℕ → ℕ}
    {lab : ∀ i, (q i).A → L i} {r f τ : ℝ} (checks : RowChecks q N lab r τ)
    (pos : 0 < τ) (grows : Tendsto N atTop atTop)
    (cheap : ∀ c : ℕ, ∀ᶠ i in atTop, LowCost (q i) (lab i) (c*N i) (f*N i)) :
    ∃ a : ℕ, ∀ᶠ i in atTop, ∀ v : ℕ, a*N i ≤ v →
      FromLeft (q i) (lab i) v ≤ (f+r+τ)*N i := by
  obtain ⟨w,C,rows,pay⟩ := checks
  have test : ∀ c : ℕ, ∀ᶠ i in atTop,
      LowCost (q i) (lab i) (c*N i) ((f+τ/5)*N i) := by
    intro c
    filter_upwards [cheap c] with i low
    obtain ⟨r,report,cost⟩ := low
    exact ⟨r,report,cost.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))⟩
  have end' := Clock.single q N lab (δf := f) (δr := r) (τ := τ/5)
    (by positivity) grows test pay rows
  rw [show 5*(τ/5)=τ by ring] at end'
  exact end'

variable (G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Target n (p n))

def Singles : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∃ D : ℝ, ∀ τ : ℝ, 0 < τ →
    ∃ (N : ℕ → ℕ) (hn : ∀ i, 0 < N i) (s : ℕ → OneSegment G),
      let q := fun i => (s i).draw analytic h (valid (N i)) (hn i)
      Tendsto N atTop atTop ∧
      (∀ᶠ i in atTop, ∀ e, ((s i).length e:ℝ) + (s i).k ≤
        3*θ*N i + Real.sqrt (N i) + D) ∧
      RowChecks q N (fun _ => id) θ τ

theorem single_tests (test : Singles G analytic h valid) : OneSegmentTests G analytic h valid := by
  intro θ ht small
  obtain ⟨D,experiments⟩ := test θ ht small
  refine ⟨D,?_⟩
  intro τ pos n
  obtain ⟨N,hn,s,grows,short,checks⟩ := experiments τ pos
  have cheap (c : ℕ) : ∀ᶠ i in atTop, LowCost ((s i).draw analytic h (valid (N i)) (hn i))
      id (c*N i) ((0:ℝ)*N i) :=
    Eventually.of_forall fun i => (s i).exact_report analytic h (valid (N i)) (hn i) _
      (by simp)
  obtain ⟨v,recover⟩ := checks.conclusion pos grows cheap
  obtain ⟨i,large,current,bound⟩ := ((grows.eventually (eventually_ge_atTop n)).and
    (short.and recover)).exists
  exact ⟨N i,hn i,s i,v*N i,large,current,by simpa only [zero_add] using bound _ le_rfl⟩

end DistinctPressure.PacketGain
