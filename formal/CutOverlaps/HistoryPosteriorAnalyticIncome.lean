import CutOverlaps.HistoryPosteriorAnalyticSample

/-! The conditional inequality, including the posterior sandwich, for
actual analytic products on arbitrary positive joint target supports. -/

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

def varying {X : Type*} [Fintype X] {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    (a : ∀ i, Target G M n (Y i)) (π : X → ∀ i, Y i) (t u : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => ∃ x y,
    labels a π t y i = labels a π t x i ∧ labels a π u x i ≠ labels a π u y i

namespace Evidence
variable {z}

variable {X : Type*} {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    {a : ∀ i, Target G M n (Y i)} {π : X → ∀ i, Y i}
    (e : Evidence z a π l m t u)

variable [Fintype X] {p : X → ℝ}

theorem posterior (hp : ∀ x, 0 < p x) (total : ∑ x, p x = 1) :
    gamma z * l * (∑ i, ∑ b, e.w b *
      disagreement p (weights z d l) (labels a π t) (e.report b) (labels a π u) i) ≤
        ∑ b, e.w b * information p (weights z d l) (withCoarse (labels a π t) (e.report b)) ∧
    ∑ b, e.w b * information p (weights z d l) (withCoarse (labels a π t) (e.report b)) ≤
      e.price p :=
  Template.sandwich (coarse := fun _ => labels a π t) (fine := fun _ => labels a π u)
    (report := e.report) e.nn (fun _ => hp) (fun _ => weight_nn z) (fun _ => total)
    (fun _ => weight_total z d l) e.bound

theorem entropy (hp : ∀ x, 0 < p x) (total : ∑ x, p x = 1) {b : ℝ} (nn : 0 ≤ b) :
    conditional p (labels a π t) (labels a π u) ≤
      factor M n b (gamma z*l)*e.price p + (varying a π t u).card*slack b n := by
  have live : 0 < M := e.live
  letI : NeZero (M^n) := ⟨(pow_pos live n).ne'⟩
  have fixed (x y : X) (h : labels a π t y = labels a π t x)
      (i : Fin d) (hi : i ∉ varying a π t u) : labels a π u x i = labels a π u y i := by
    by_contra ne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,congrFun h i,ne⟩)
  have h := Template.labels (n := n) (coarse := fun _ => labels a π t) (fine := fun _ => labels a π u)
    (report := e.report) e.nn (fun _ => hp) (fun _ => weight_nn z) (fun _ => total)
    (fun _ => weight_total z d l) e.bound e.one (varying a π t u) (fun _ => fixed)
    e.growth (show 1 ≤ (M:ℝ) by exact_mod_cast e.live) (by simp) nn
  rw [←Finset.sum_mul,e.one,one_mul] at h
  exact h

end Evidence

end CutOverlaps.History.Posterior.Analytic
