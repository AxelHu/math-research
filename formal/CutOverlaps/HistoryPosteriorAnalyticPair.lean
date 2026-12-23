import CutOverlaps.HistoryPosteriorAnalyticLaw

/-! Pass from the complete two-history guard estimate to collisions
on an arbitrary finite source, allowing correlations across positions. -/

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


variable {X A Z : Type*} (h : Pattern z.S d l)
    (a : X → Fin d → Piece G) (report : Fill z d l → X → Z)
    (v : X → Fin d → A)

theorem collision_bound (hd : 0 < d) (long : 1 ≤ gamma z*l)
    (start : size z M*m ≤ t) (late : t ≤ u)
    (live : ∀ x i, 0 < (a x i).length)
    (cap : ∀ x w, (h.product (a x) w).length ≤ m)
    (x y : X) (same : ∀ i, (a x i).length = (a y i).length)
    (near : ∀ i p, dist ((a x i).act p) ((a y i).act p) ≤ period t)
    (apart : ∀ i, v x i ≠ v y i → ∃ p,
      2*period (u+M*n+1) < dist ((a x i).act p) ((a y i).act p))
    (last : ∀ w, report w y = report w x → ∀ p : unitInterval,
      dist ((h.product (a x) w).act p) ((h.product (a y) w).act p) ≤
        period (size z M*(m+1)^2*(u+n+1))) :
    collision (weights z d l) report x y ≤ tolerance (gamma z*l*hamming (v x) (v y)) := by
  let i₀ : Fin d := ⟨0,hd⟩
  let tag := fun (x : X) (i : Fin d) => (x,v x i)
  let read := fun w (b : Row (X × A) d) => report w (b i₀).1
  have total : d ≤ m := by
    let w := Classical.arbitrary (Fill z d l)
    exact (length_bound h (a x) w (live x)).trans (cap x w)
  have full := Pattern.witness z h (a x) (a y) (tag x) (tag y) Prod.snd read
    (period_pos t).le (Nat.succ_pos (u+M*n)) (cap x) (cap y) same near
    (room z start (hd.trans_le total) total) apart
    (fun w eq p => (last w eq p).trans (tolerance_anti
      (Nat.cast_le.mpr (finish_budget z start late n))))
  have raw := collision_of_guardWitness (weight_nn z)
    (pow_nonneg z.positive l) (pow_le_one₀ z.positive z.decay.le) full
  rw [tolerance_multiple]
  exact raw.trans (pow_le_pow_left₀
    (mul_nonneg (by norm_num) (pow_nonneg z.positive l)) (gain z long) _)

end CutOverlaps.History.Posterior.Analytic
