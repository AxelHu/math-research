import CutOverlaps.PlaceSelectCollisionLevel

/-! A single choice of constants and slot alphabet works for every
trial. In the separated case any uniformly sampled slot is enough. -/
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

structure Plan (φ : A → ℂ → ℂ) (I : Set ℂ) (M : ℕ) where
  S : Deck A
  C : ℕ
  b : ℕ
  scale : 0 < C
  many : 0 < b
  reason : Separated φ I C ∨
    ∃ (r : Context φ I) (z : r.Reserve), S = z.S ∧ C = size z M ∧ Enough z M b

section
variable [Fintype A]
open MeasureTheory ProbabilityTheory Cylinder

theorem plan {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    (p : Normal F K D I V i q) (M : ℕ) : Nonempty (Plan φ I M) := by
  by_cases low : ExponentialLower φ I
  · obtain ⟨E,sep⟩ := separated low
    let n := Fintype.card (Word A 1)
    letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
    let e : Word A 1 ≃ Fin n := Fintype.equivFin _
    have fair (u : Fin n) : (coin n).real {u} = (Fintype.card (Fin n):ℝ)⁻¹ := by
      rw [measureReal_def,coin,uniformOn_univ]
      simp
    let S : Deck A :=
      { A := Fin n, ν := coin n, length := 1, positive := Nat.one_pos, spell := e, fair := fair }
    refine ⟨S,E+1,1,Nat.succ_pos _,Nat.one_pos,Or.inl ?_⟩
    intro a b ha len close
    exact sep a b ha len fun x hx =>
      (close x hx).trans (History.Jet.anti (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  obtain ⟨r⟩ := context p low
  obtain ⟨z⟩ := r.reserve
  obtain ⟨b,long⟩ := enough z M
  exact ⟨z.S,size z M,b,(Nat.le_add_right _ _).trans (le_max_left _ _),long.1,
    Or.inr ⟨r,z,rfl,rfl,long⟩⟩

end

namespace Plan
variable (w : Plan φ I M) (a : Target φ I M n X)

abbrev Choices (d l : ℕ) := Row (Word w.S.A l) d

def mass (d l : ℕ) := wordLaw (Line.Iid.weight w.S.ν (n := l)) d

structure Valid (h : Pattern w.S d l) (report : w.Choices d l → Row X d → B)
    (m t u : ℕ) : Prop where
  cap : ∀ x v, (h.product (a.row x) v).length ≤ m
  final : ∀ x y, (∀ i, a.tag t (y i) = a.tag t (x i)) →
    ∀ v, report v y = report v x → ∀ s ∈ I,
      dist (run (h.product (a.row x) v) s) (run (h.product (a.row y) v) s)
        ≤ period (w.C*(m+1)^2*(u+n+1))

omit [Nonempty A] in
theorem length [Nonempty X] (hd : 0 < d)
    {h : Pattern w.S d l} {report : w.Choices d l → Row X d → B}
    (v : w.Valid a h report m t u) : a.length ≤ m := by
  let x := Classical.arbitrary (Row X d)
  let r := Classical.arbitrary (w.Choices d l)
  let i : Fin d := ⟨0,hd⟩
  have cap := v.cap x r
  rw [h.factor _ _ i,Pattern.endAt,Pattern.sent,List.length_append,List.length_append,
    List.length_append,Target.row,a.len] at cap
  omega

end Plan

end CutOverlaps.History.Sets.Shield
