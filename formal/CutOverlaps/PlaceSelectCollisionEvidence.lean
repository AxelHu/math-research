import CutOverlaps.PlaceSelectCollisionPenalty

/-! A report can depend on the entire filled template and the
coarse labels. Its diameter is required only with those data fixed. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l t u M : ℕ}
omit [Fintype A]

variable {r : Context φ I} (z : r.Reserve) {b : ℕ}
    {X : Type*} [Fintype X] (a : Target φ I M n X)
    {B : Type*}

def Target.row (x : Row X d) (i : Fin d) := a.word (x i)

structure Accurate (h : Pattern z.S d l) (report : Fill z d l → Row X d → B)
    (m t u : ℕ) : Prop where
  cap : ∀ x w, (h.product (a.row x) w).length ≤ m
  final : ∀ x y, (∀ i, a.tag t (y i) = a.tag t (x i)) →
    ∀ w, report w y = report w x → ∀ v ∈ I,
      dist (run (h.product (a.row x) w) v) (run (h.product (a.row y) w) v)
        ≤ period (size z M*(m+1)^2*(u+n+1))

theorem collisions (live : 1 ≤ M) (hd : 0 < d)
    (early : size z M*m ≤ t) (late : t ≤ u)
    {h : Pattern z.S d l} {report : Fill z d l → Row X d → B}
    (ok : Accurate z a h report m t u)
    (x y : Row X d) (same : ∀ i, a.tag t (y i) = a.tag t (x i)) :
    collision (weights z d l) report x y ≤
      (2*z.factor^l)^hamming (fun i => a.tag u (x i)) (fun i => a.tag u (y i)) := by
  have positive (i : Fin d) : 0 < (a.row x i).length := by rw [Target.row,a.len]; exact a.positive
  have total : d ≤ m :=
    (length_bound h (a.row x) (Classical.arbitrary _) positive).trans (ok.cap _ _)
  have full := Pattern.witness z h (a.row x) (a.row y) x y (a.tag u) report
    (period_pos t).le (Nat.succ_pos (u+M*n)) (ok.cap x) (ok.cap y)
    (fun i => (a.len _).trans (a.len _).symm)
    (fun i => a.near live (same i).symm) (room z early (hd.trans_le total) total)
    (fun _ ne => a.apart live ne)
    (fun w he v hv => (ok.final x y same w he v hv).trans
      (History.Jet.anti (finish_budget z early late n)))
  exact collision_of_guardWitness (weight_nn z)
    (pow_nonneg z.positive l) (pow_le_one₀ z.positive z.decay.le) full

theorem single [Nonempty X] (live : 1 ≤ M) (hn : 0 < n)
    (long : Enough z M b) (slots : b*n ≤ l) (hd : 0 < d)
    (early : size z M*m ≤ t) (late : t ≤ u)
    {h : Pattern z.S d l} {report : Fill z d l → Row X d → B}
    (ok : Accurate z a h report m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1) :
    CollisionSum.entropy p (a.tag u) - CollisionSum.entropy p (a.tag t) ≤
      reported (wordLaw p d) (weights z d l) (fun x i => a.tag t (x i)) report / d +
      ((occupied (a.tag u):ℝ) - occupied (a.tag t)) * slack M n := by
  have nn := reported_nonneg (wordLaw_pos hp d) (weight_nn (d := d) (l := l) z)
    (fun x i => a.tag t (x i)) report
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have err := charge_small z live long hn slots a.card
  apply refinement_charge p (a.parent late) (div_nonneg nn pos.le) (slack_nonneg M n)
  have raw := row_entropy hp ht (weight_nn z) (weight_total z d l) (a.tag t) (a.tag u) report
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg z.positive l))
    (collisions z a live hd early late ok)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add,mul_div_cancel₀ _ pos.ne']
  exact raw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left err pos.le))

end CutOverlaps.History.Sets.Shield
