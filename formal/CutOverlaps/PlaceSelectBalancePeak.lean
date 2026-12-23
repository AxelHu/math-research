import CutOverlaps.PlaceSelectBalanceLower
import CutOverlaps.PlaceSelectBalanceEnergy

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

variable [Fintype A]

def score (q : Sim.Frame A) (s d : ℝ) (W : Finset (List A)) (w : List A) :=
  height q s W w + d * energy w

def eligible (F : OpenFamily Ω q.map) (s d : ℝ) : Set ℝ :=
  {x | ∀ N : ℕ, ∃ W w, Pool F W w ∧ N ≤ w.length ∧ x * w.length < score q s d W w}

structure Peak (F : OpenFamily Ω q.map) (s d p : ℝ) : Prop where
  pos : 0 < d
  gap : d * Fintype.card A < p
  near : ∀ x < p, x ∈ eligible F s d
  cap : ∀ y > p, ∃ C : ℝ, 0 ≤ C ∧
    ∀ W w, Pool F W w → score q s d W w ≤ y * w.length + C

variable {d p : ℝ}

theorem Pool.bounded (h : Pool F W w) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    score q s d W w ≤ (Real.log (Fintype.card A) + d * Fintype.card A) * w.length := by
  rw [score,add_mul,mul_assoc]
  exact add_le_add (h.upper hs) (mul_le_mul_of_nonneg_left (energy_bound w) hd)

theorem peak_of_eligible (hs : 0 ≤ s) (hd : 0 < d) (hi : p ∈ eligible F s d)
    (large : d * Fintype.card A < p) : ∃ r, Peak F s d r := by
  let B := Real.log (Fintype.card A) + d * Fintype.card A
  have bdd : BddAbove (eligible F s d) := by
    refine ⟨B,?_⟩
    intro x hx
    obtain ⟨W,w,h,n,e⟩ := hx 1
    exact le_of_lt (lt_of_mul_lt_mul_right (e.trans_le (h.bounded hs hd.le))
      (Nat.cast_nonneg _))
  have live : (eligible F s d).Nonempty := ⟨p,hi⟩
  refine ⟨sSup (eligible F s d),hd,large.trans_le (le_csSup bdd hi),?_,?_⟩
  · intro x h N
    obtain ⟨y,m,e⟩ := exists_lt_of_lt_csSup live h
    obtain ⟨W,w,k,n,t⟩ := m N
    exact ⟨W,w,k,n,lt_of_le_of_lt (mul_le_mul_of_nonneg_right e.le (Nat.cast_nonneg _)) t⟩
  intro y hy
  have no : y ∉ eligible F s d := fun h => hy.not_ge (le_csSup bdd h)
  simp only [eligible,Set.mem_setOf_eq] at no
  push Not at no
  obtain ⟨N,low⟩ := no
  have b : 0 ≤ max B 0 * (N:ℝ) := by positivity
  refine ⟨_,b,?_⟩
  intro W w h
  by_cases e : N ≤ w.length
  · exact (low W w h e).trans (le_add_of_nonneg_right b)
  have yy := lt_trans (lt_of_le_of_lt (mul_nonneg hd.le (Nat.cast_nonneg _))
    (large.trans_le (le_csSup bdd hi))) hy
  apply le_add_of_nonneg_of_le (mul_nonneg yy.le (Nat.cast_nonneg _))
  exact (h.bounded hs hd.le).trans
    (mul_le_mul (le_max_left B 0) (by exact_mod_cast (not_le.mp e).le)
      (Nat.cast_nonneg _) (le_max_right B 0))

end Balance

end CutOverlaps.History.Sets.Guard
