import CutOverlaps.PlaceSelectCollisionEvidence

/-! Average over an independent finite template. The template law
may vanish on some records and may contain additional report seeds. -/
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

theorem templates [Nonempty X] {G J : Type*} [Fintype G] [Fintype J]
    (live : 1 ≤ M) (hn : 0 < n)
    (long : Enough z M b) (slots : b*n ≤ l) (hd : 0 < d)
    (early : size z M*m ≤ t) (late : t ≤ u)
    (h : G → Pattern z.S d l) (e : G × Fill z d l ≃ J)
    (report : J → Row X d → B)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * weights z d l w)
    (ok : ∀ g, 0 < q g → Accurate z a (h g) (fun w => report (e (g,w))) m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1) :
    conditional p (a.tag t) (a.tag u) ≤
      reported (wordLaw p d) P (fun x i => a.tag t (x i)) report / d +
      ((occupied (a.tag u):ℝ) - occupied (a.tag t)) * slack M n := by
  let c := fun x : Row X d => fun i => a.tag t (x i)
  let rate (g : G) := reported (wordLaw p d) (weights z d l) c (fun w => report (e (g,w)))
  let cost := ((occupied (a.tag u):ℝ) - occupied (a.tag t)) * slack M n
  have product : reported (wordLaw p d) P c report = ∑ g, q g * rate g := by
    rw [reported,←e.sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [law,rate,reported,Finset.mul_sum,mul_assoc]
  have nested : ∀ x y, a.tag u y = a.tag u x → a.tag t y = a.tag t x := by
    intro x y he
    rw [a.parent late y,a.parent late x,he]
  rw [conditional_of_refinement p _ _ nested,product]
  let score := CollisionSum.entropy p (a.tag u) - CollisionSum.entropy p (a.tag t)
  have each (g : G) : q g * score ≤ q g * (rate g / d + cost) := by
    rcases (hq g).eq_or_lt with eq|pos
    · rw [←eq,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (single z a live hn long slots hd early late (ok g pos) hp ht) pos.le
  have avg := Finset.sum_le_sum (s := Finset.univ) (fun g _ => each g)
  simp only [mul_add,←mul_div_assoc,Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_mul,
    total,one_mul] at avg
  exact avg

end CutOverlaps.History.Sets.Shield
