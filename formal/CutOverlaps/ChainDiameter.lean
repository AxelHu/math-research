import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic

/-! Components of a finite list of points at a prescribed
distance. Repeated entries are allowed. A new point enters the
successive balls at every step before the component is exhausted. -/

noncomputable section
open Relation
namespace CutOverlaps.Components

variable {Ω M : Type*} [PseudoMetricSpace M] {F : Ω → M} {δ δ' : ℝ} {x y : Ω}

def cluster (F : Ω → M) (δ : ℝ) (x : Ω) : Set Ω :=
  {z | ReflTransGen (fun u v => dist (F u) (F v) ≤ δ) x z}

theorem cluster_iff :
    cluster F δ x = cluster F δ y ↔
      ReflTransGen (fun u v => dist (F u) (F v) ≤ δ) x y := by
  constructor
  · intro e
    change y ∈ cluster F δ x
    rw [e]
    exact ReflTransGen.refl
  · intro h
    have sym : Symmetric (fun u v => dist (F u) (F v) ≤ δ) := by
      intro u v t
      rw [dist_comm]
      exact t
    exact Set.ext fun _ => ⟨fun r => (ReflTransGen.symmetric sym h).trans r,fun r => h.trans r⟩

theorem linked (h : dist (F x) (F y) ≤ δ) : cluster F δ x = cluster F δ y :=
  cluster_iff.mpr (ReflTransGen.single h)

theorem separated (h : cluster F δ x ≠ cluster F δ y) : δ < dist (F x) (F y) :=
  lt_of_not_ge (fun e => h (linked e))

theorem nested (h : δ ≤ δ') (same : cluster F δ x = cluster F δ y) :
    cluster F δ' x = cluster F δ' y := by
  apply cluster_iff.mpr
  have reachable := cluster_iff.mp same
  clear same
  induction reachable with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ih.tail (e.trans h)

theorem bounded [Fintype Ω] (nn : 0 ≤ δ) (same : cluster F δ x = cluster F δ y) :
    dist (F x) (F y) ≤ (Fintype.card Ω:ℝ) * δ := by
  classical
  by_contra! far
  let B (k : ℕ) := Finset.univ.filter fun z => dist (F x) (F z) ≤ (k:ℝ) * δ
  have mem (k : ℕ) (z : Ω) : z ∈ B k ↔ dist (F x) (F z) ≤ (k:ℝ) * δ := by
    simp [B]
  have step (k : ℕ) (hk : k < Fintype.card Ω) : B k ⊂ B (k+1) := by
    constructor
    · intro z hz
      exact (mem _ _).mpr (((mem _ _).mp hz).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) nn))
    · intro back
      have hit : y ∈ B k := by
        have reachable := cluster_iff.mp same
        clear same far
        induction reachable with
        | refl => exact (mem _ _).mpr (by rw [dist_self]; positivity)
        | @tail u v _ e ih =>
          apply back
          apply (mem _ _).mpr
          rw [Nat.cast_succ,add_mul,one_mul]
          exact (dist_triangle _ (F u) _).trans (add_le_add ((mem _ _).mp ih) e)
      exact far.not_ge (((mem _ _).mp hit).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) nn))
  have grow (k : ℕ) (hk : k ≤ Fintype.card Ω) : k < (B k).card := by
    induction k with
    | zero =>
      exact Finset.card_pos.mpr ⟨x,(mem _ _).mpr (by simp)⟩
    | succ k ih =>
      exact lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card (step k hk))
  exact (grow _ le_rfl).not_ge (Finset.card_le_univ _)

end CutOverlaps.Components
