import CutOverlaps.HistoryPosteriorAnalyticPair
import CutOverlaps.HistoryPosteriorAnalyticLabels

/-! The hypothesis involves only a length bound and a diameter for
each actual report cell. The targets can have different supports at
different positions. A common finite code merely names the components. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open DistinctPressure.PacketGain.Guarding CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior.Analytic
open Components Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {n m d l k u t M : ℕ}
    {r : Atlas G} (z : r.Reserve)


variable {X Z : Type*} {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    (a : ∀ i, Target G M n (Y i)) (π : X → ∀ i, Y i)
    (h : Pattern z.S d l) (report : Fill z d l → X → Z)

def fields (x : X) (i : Fin d) := (a i).piece (π x i)
def labels (v : ℕ) (x : X) (i : Fin d) := (a i).code v (π x i)

structure Tested (m t u : ℕ) : Prop where
  length : ∀ x w, (h.product (fields a π x) w).length ≤ m
  diameter : ∀ x y, labels a π t y = labels a π t x →
    ∀ w, report w y = report w x → ∀ p : unitInterval,
      dist ((h.product (fields a π x) w).act p) ((h.product (fields a π y) w).act p)
        ≤ period (size z M*(m+1)^2*(u+n+1))

theorem collisions (hd : 0 < d) (live : 1 ≤ M) (long : 1 ≤ gamma z*l)
    (start : size z M*m ≤ t) (late : t ≤ u)
    (sample : Tested z a π h report m t u) :
    ∀ x y, labels a π t y = labels a π t x →
      collision (weights z d l) report x y ≤ tolerance
        (gamma z*l*hamming (labels a π u x) (labels a π u y)) := by
  intro x y eq
  refine collision_bound z h (fields a π) report (labels a π u)
    hd long start late (fun _ i => (a i).positive) sample.length x y
    (fun _ => rfl) ?_ ?_ (sample.diameter x y eq)
  · intro i v
    exact (a i).near live ((a i).embed.injective (congrFun eq i).symm) v
  · intro i ne
    exact (a i).apart live (fun bad => ne (congrArg (a i).embed bad))

theorem installed (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (crowd : ¬ ∃ E, Cylinder.Separated G E) :
    ∃ r : Atlas G, Nonempty r.Reserve := by
  obtain ⟨r⟩ := Guarding.atlas analytic moves np crowd
  exact ⟨r,r.reserve⟩

end CutOverlaps.History.Posterior.Analytic
