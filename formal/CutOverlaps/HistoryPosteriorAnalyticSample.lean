import CutOverlaps.HistoryPosteriorAnalyticTest

/-! A family of genuine tests, with the template sampled independently
of the target vector. Additional independent guard choices may be included
in the template. No distributional assumption on the target is made here. -/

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

structure Evidence {X : Type*} {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    (a : ∀ i, Target G M n (Y i)) (π : X → ∀ i, Y i) (l m t u : ℕ) where
  B : Type
  [finite : Fintype B]
  Z : Type
  w : B → ℝ
  nn : ∀ b, 0 ≤ w b
  one : ∑ b, w b = 1
  pattern : B → Pattern z.S d l
  report : B → Fill z d l → X → Z
  hd : 0 < d
  live : 1 ≤ M
  long : 1 ≤ gamma z*l
  start : size z M*m ≤ t
  late : t ≤ u
  sample : ∀ b, Tested z a π (pattern b) (report b) m t u

attribute [instance] Evidence.finite

def active {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    (a : ∀ i, Target G M n (Y i)) (t u : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => ∃ x y,
    (a i).tag t y = (a i).tag t x ∧ (a i).tag u x ≠ (a i).tag u y

namespace Evidence
variable {z}

variable {X : Type*} {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    {a : ∀ i, Target G M n (Y i)} {π : X → ∀ i, Y i}
    (e : Evidence z a π l m t u)

include e in
theorem growth : 0 < gamma z*l := zero_lt_one.trans_le e.long

theorem bound (b : e.B) :
    ∀ x y, labels a π t y = labels a π t x →
      collision (weights z d l) (e.report b) x y ≤ tolerance
        (gamma z*l*hamming (labels a π u x) (labels a π u y)) :=
  collisions z a π (e.pattern b) (e.report b) e.hd e.live e.long e.start e.late (e.sample b)

theorem known (x y : X) (same : labels a π t y = labels a π t x)
    (i : Fin d) (hi : i ∉ active a t u) :
    labels a π u x i = labels a π u y i := by
  by_contra ne
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,π x i,π y i,
    (a i).embed.injective (congrFun same i),fun eq => ne (congrArg (a i).embed eq)⟩)

variable [Fintype X]

def price (p : X → ℝ) :=
  Template.average e.w p (fun _ => weights z d l) (labels a π t) e.report

theorem price_nonneg {p : X → ℝ} (hp : ∀ x, 0 < p x) : 0 ≤ e.price p :=
  Template.average_nonneg e.nn (fun _ => weight_nn z) hp _ _

end Evidence

end CutOverlaps.History.Posterior.Analytic
