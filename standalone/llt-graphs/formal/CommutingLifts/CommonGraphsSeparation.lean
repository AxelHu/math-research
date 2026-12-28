module
public import CommutingLifts.CommonGraphsAggregate

/-!
# The minimum-cover inequality excludes every remaining first row
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {n : ℕ} {P : Bag (Fin n) R}

theorem gap (hn : 10 ≤ n) :
    2 * n.choose 2 + (n-3).choose 3 + 11 < n.choose 3 + 2*n := by
  obtain ⟨a,ha,rfl⟩ : ∃ a, 7 ≤ a ∧ n=a+3 := ⟨n-3,by omega,by omega⟩
  rw [Nat.add_sub_cancel]
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    have h : (a+3).choose 2 = a.choose 2 + (a + (a+1) + (a+2)) := by
      rw [Nat.choose_succ_succ' (a+2) 1,Nat.choose_succ_succ' (a+1) 1,
        Nat.choose_succ_succ' a 1]
      simp only [Nat.choose_one_right,show 1+1=(2:ℕ) by rfl]
      omega
    rw [show a+1+3=a+3+1 by omega,Nat.choose_succ_succ' (a+3) 2,
      Nat.choose_succ_succ' (a+3) 1,Nat.choose_succ_succ' a 2,Nat.choose_one_right]
    simp only [show 1+1=(2:ℕ) by rfl,show 2+1=(3:ℕ) by rfl]
    omega

theorem Full.long (h : Full P 3) (hn : 10 ≤ n) : False := by
  have hu : 6 ≤ n := by omega
  have hv : 7 ≤ n := by omega
  have ht : P.mass (fun _ => 2 * 1) + (2:R) * n ≤
      n.choose 3 + ((n-3).choose 3 + ((5:R) + 6*1)) := by
    have e : P.mass (fun G => 2*1 + 2 * G.removed univ 2) ≤
        P.mass (fun G => G.freq univ (n-3) 0 +
          (Net.hot 3 (G.width univ 3) + (hit (G.size univ) 8 + 6 * hit (G.size univ) 3))) :=
      Bag.mono_mass (fun i => by
        simpa only [Large,card_univ,Fintype.card_fin,mul_one] using (h.deck hu i).large)
    rw [Bag.mass_add,Bag.mass_scale _ 2 (fun G => G.removed univ 2),
      (h.deleted hv).1,Bag.mass_add _ (fun G => G.freq univ (n-3) 0),
      Bag.mass_add _ (fun G => Net.hot 3 (G.width univ 3)),Bag.mass_add,
      Bag.mass_scale _ 6,h.covers hu,h.hot hu,(h.sizes hv).1] at e
    push_cast at e
    exact e.trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add (h.eight hn) le_rfl)))
  rw [Bag.mass_scale,h.total (k:=2)] at ht
  have eb : (n.choose 3 : R) + 2*n ≤ 2*n.choose 2 + (n-3).choose 3 + 11 := by
    calc
      _ = 2*((n.choose 3:R)-n.choose 2) + 2*n + (2*n.choose 2 - n.choose 3) := by ring
      _ ≤ n.choose 3 + ((n-3).choose 3 + (5 + 6*1)) + (2*n.choose 2 - n.choose 3) :=
          add_le_add_left ht _
      _ = _ := by ring
  have hb : n.choose 3 + 2*n ≤ 2*n.choose 2 + (n-3).choose 3 + 11 := by exact_mod_cast eb
  exact (gap hn).not_ge hb

theorem Full.impossible (h : Full P 3) (hn : 7 ≤ n) : False := by
  rcases lt_or_ge n 10 with e|e
  · exact h.short hn (by omega)
  exact h.long e

end Net

end CommonGraphs

end
end CommutingLifts
