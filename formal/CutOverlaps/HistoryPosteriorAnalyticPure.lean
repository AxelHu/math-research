import CutOverlaps.HistoryPosteriorAnalyticIncome

/-! The pure multiplicative estimate for independent, possibly
non-identical analytic target maps. -/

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

namespace Target
variable {Y : Type*} [Fintype Y] (a : Target G M n Y)

theorem code_eq {x y : Y} : a.code t y = a.code t x ↔ a.tag t y = a.tag t x :=
  a.embed.injective.eq_iff

theorem price_eq (p : Y → ℝ) (t u : ℕ) :
    conditional p (a.code t) (a.code u) = conditional p (a.tag t) (a.tag u) := by
  unfold conditional
  congr 1
  · exact entropy_same p (fun _ _ => by simp only [Prod.mk.injEq,code_eq])
  · exact entropy_same p (fun _ _ => code_eq _)

end Target

namespace Evidence
variable {z} {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    {a : ∀ i, Target G M n (Y i)}
    (e : Evidence z a id l m t u)

theorem independent {p : ∀ i, Y i → ℝ}
    (hp : ∀ i x, 0 < p i x) (total : ∀ i, ∑ x, p i x = 1)
    {b : ℝ} (nn : 0 ≤ b) (hn : 1 ≤ n) (atom : ∀ i x, tolerance (b*n) ≤ p i x) :
    (1-tolerance n)/factor M n (b+2) (gamma z*l) *
        (∑ i, conditional (p i) ((a i).tag t) ((a i).tag u)) ≤
      e.price (Product.law p) := by
  have live : 0 < M := e.live
  letI : NeZero (M^n) := ⟨(pow_pos live n).ne'⟩
  have h := Template.pure_average (n := n) (a := b) (M := (M:ℝ)) (L := gamma z*l)
    (u := p) (Q := fun _ : e.B => weights z d l) e.nn e.one (fun _ => weight_nn z)
    (fun _ => weight_total z d l) hp total
    (fun i => (a i).code t) (fun i => (a i).code u) e.report e.bound
    e.growth (show 1 ≤ (M:ℝ) by exact_mod_cast e.live) (by simp) nn hn atom
  simp only [Target.price_eq] at h
  -- The dependent-product theorem uses the classical equality test
  -- on its index type. The labels here are indexed by Fin d.
  let src := @Pi.instFintype (Fin d) Y (fun i j => Classical.propDecidable (i = j))
    inferInstance inferInstance
  have eq : src = @Pi.instFintype (Fin d) Y (instDecidableEqFin d) (Fin.fintype d)
      inferInstance := Subsingleton.elim _ _
  unfold price
  rw [←eq]
  exact h

end Evidence

end CutOverlaps.History.Posterior.Analytic
