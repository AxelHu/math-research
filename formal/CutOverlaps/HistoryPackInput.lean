import CutOverlaps.HistoryPackRecover
import CutOverlaps.HistoryPackLength
import CutOverlaps.HistoryPlaneAnchors
import CutOverlaps.PlaneGainAngles

/-! The analytic pair supplies the planar word experiment once
single-step increments are available. The turn budget is fixed
before the observation precision is chosen. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open GroupGain Phase
variable [Nonempty A] {q : Step.Planar f K} {L : Bool → Word A l} {b : ℕ}
    {B C δ ε : ℝ}

open Geometric Angles

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {E : Set ℂ} (r : Realized f E Bool) (p : Process A)

theorem packets (d : Distortion.Data f K)
    (coded : ∀ y, (r.observation.point y : ℂ) ∈ K) (ho : o ∈ K)
    (read : Reading L q) (inc : q.Increments p) : PlaneGain.Hypothesis r p L := by
  obtain ⟨C,δ,pc,pd,cost⟩ := log_bound d
  obtain ⟨B,hB⟩ := read.bounded
  have nn : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ : Fin 0 => Classical.arbitrary A) o ho)
  intro ε pos thin
  obtain ⟨c,hc,A₀,step⟩ := inc ε pos thin
  refine ⟨c,hc,?_⟩
  intro n _
  obtain ⟨D,upper⟩ := widths d pc pd n A₀
  refine ⟨D,⌈(n:ℝ) * (B+Real.pi+Real.pi) + 5⌉₊,?_⟩
  filter_upwards [step,eventually_gt_atTop 0] with N gain hN
  obtain ⟨b,big,len,small,close,error⟩ := upper N hN
  refine ⟨b,len,term q L o b,?_,?_,?_⟩
  · intro a
    have eq : (fun v => term q L o b a false v - term q L o b a true v) =
        (fun v : Word A b => q.signal a.1 (product f v (product f a.2 o))) :=
      funext (gap q L o a)
    rw [eq]
    intro Y _ _ _ ν _ x small
    exact gain b big a.1 _ (Curve.forward d a.2 ho) ν x small
  · intro y u v same
    exact (Curve.tight d L u v same (coded y)).trans close
  intro y
  obtain ⟨offset,fold⟩ := folded d read ho cost small (B := B) hB nn n
    (coded y) (error.trans (short_period N))
  refine ⟨offset,fun w => ?_⟩
  obtain ⟨k,price,bound⟩ := fold w
  exact ⟨k,price,bound.trans error⟩

theorem angles (hp : p.Positive) (d : Distortion.Data f K)
    (coded : ∀ y, (r.observation.point y : ℂ) ∈ K) (live : K.Nonempty)
    (family : RealMultipliers.OpenFamily Δ f) (sub : K ⊆ Δ)
    (nr : ¬ RealMultipliers.AllReal Δ f) (na : ¬ HolomorphicOverlaps.AffineIn Δ f)
    (growth : ∀ q : Step.Planar f K, q.Separated → q.Increments p) :
    FiniteAngles p r.observation polar := by
  obtain ⟨l,L,q,read,sep,_⟩ := planar_reading d family sub live nr na
  obtain ⟨x,hx⟩ := live
  exact PlaneGain.grouped_angles r p hp L read.distinct
    (packets r p d coded hx read (growth q sep))

end CutOverlaps.History.Plane
