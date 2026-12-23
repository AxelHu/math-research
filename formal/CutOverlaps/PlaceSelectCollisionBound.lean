import CutOverlaps.PlaceSelectCollisionPlan

/-! The same statement handles both the separated and the crowded
case. Neither the template weights nor the report alphabet are
fixed when the slot alphabet and budgets are selected. -/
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

variable {X : Type*} [Fintype X] {B : Type*}

namespace Plan
variable (W : Plan φ I M) (a : Target φ I M n X)

theorem estimate [Nonempty X] {G J : Type*} [Fintype G] [Fintype J]
    (live : 1 ≤ M) (hn : 0 < n) (slots : W.b*n ≤ l) (hd : 0 < d)
    (early : W.C*m ≤ t) (late : t ≤ u)
    (h : G → Pattern W.S d l) (e : G × W.Choices d l ≃ J)
    (report : J → Row X d → B)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * W.mass d l w)
    (ok : ∀ g, 0 < q g → W.Valid a (h g) (fun w => report (e (g,w))) m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1) :
    conditional p (a.tag t) (a.tag u) ≤
      reported (wordLaw p d) P (fun x i => a.tag t (x i)) report / d +
      ((occupied (a.tag u):ℝ) - occupied (a.tag t)) * slack M n := by
  by_cases sep : Separated φ I W.C
  · obtain ⟨g,hg⟩ : ∃ g, 0 < q g := by
      by_contra! no
      have zero := Finset.sum_nonpos (s := Finset.univ) (fun g _ => no g)
      exact one_pos.not_ge (total ▸ zero)
    have len := W.length a hd (ok g hg)
    rw [sep.free a live ((Nat.mul_le_mul_left _ len).trans early) p u]
    have nonneg (j : J) : 0 ≤ P j := by
      obtain ⟨⟨g,w⟩,rfl⟩ := e.surjective j
      rw [law]
      simp only [mass,wordLaw,Line.Iid.weight]
      exact mul_nonneg (hq g) (Finset.prod_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => MeasureTheory.measureReal_nonneg)
    have rep := reported_nonneg (wordLaw_pos hp d) nonneg
      (fun x i => a.tag t (x i)) report
    have card := (occupied_step (a.parent late)).1
    exact add_nonneg (div_nonneg rep (Nat.cast_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast card)) (slack_nonneg M n))
  obtain ⟨S,C,b,scale,many,reason⟩ := W
  obtain ⟨r,z,rfl,rfl,long⟩ := reason.resolve_left sep
  apply templates z a live hn long slots hd early late h e report hq total law _ hp ht
  intro g hg
  exact ⟨(ok g hg).cap,(ok g hg).final⟩

end Plan

end CutOverlaps.History.Sets.Shield
