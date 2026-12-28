module
public import CommutingLifts.CommonGraphsNewton
public import CommutingLifts.CommonGraphsLarge

/-!
# Extract the weight of the nested pattern and count all minimum covers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {n a l : ℕ} {P : Bag (Fin n) R}

theorem Bag.threshold (B : Bag V R) (w : Stat V) (ha : a ≤ n)
    (hp : ∀ i, w (B.graph i) ≤ n)
    (he : ∀ j, a ≤ j → B.mass (fun G => (w G).choose j) = n.choose (j+l)) :
    B.mass (fun G => hot a (w G)) = (n-a).choose l := by
  obtain ⟨c,hc,hf⟩ := Pascal.expand (fun x => (Pascal.step a 0 x : R))
    (a:=a) (fun x h => by simp [Pascal.step,not_le.mpr h]) (n+1)
  have hm := Pascal.shift c n (Nat.lt_succ_self n) hf l
  rw [Pascal.step,ite_eq_left ha] at hm
  have h (x : ℕ) (hx : x ≤ n) :
      (hot a x : R) = ∑ j ∈ range (n+1), c j * x.choose j := by
    simpa [hot,Pascal.step] using (hf x (Nat.lt_succ_of_le hx))
  rw [hm,Bag.mass]
  simp only [h _ (hp _),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j a with e|e
  · simp [hc j e]
  rw [← he j e,Bag.mass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem Full.height (h : Full P 3) (hn : 6 ≤ n) (j : ℕ) (hj : 3 ≤ j) :
    P.mass (fun G => (G.width univ 3).choose j) = n.choose (j+3) := by
  calc
    _ = P.mass (fun G => G.freq univ (j+3) (3*j)) := by
      rw [add_comm j 3]
      exact Bag.congr_mass fun i => ((h.deck hn i).width_three.2.2 j hj).symm
    _ = _ := by
      rw [h.observed _ _ 1 (fun _ he => Block.full_block he hj),Int.cast_one,mul_one]

theorem Full.hot (h : Full P 3) (hn : 6 ≤ n) :
    P.mass (fun G => hot 3 (G.width univ 3)) = (n-3).choose 3 := by
  apply P.threshold (a:=3) (n:=n) (l:=3) (fun G => G.width univ 3) (by omega)
  · intro i
    simpa using (h.deck hn i).width_three.1
  exact h.height hn

theorem Full.covers (h : Full P 3) (hn : 6 ≤ n) :
    P.mass (fun G => G.freq univ (n-3) 0) = n.choose 3 := by
  rw [h.observed _ _ 1 (fun _ hu => Block.covers (by omega) hn),Int.cast_one,mul_one,
    Nat.choose_symm (by omega : 3 ≤ n)]

theorem Full.eight (h : Full P 3) (hn : 10 ≤ n) :
    P.mass (fun G => hit (G.size univ) 8) ≤ 5 := by
  rw [h.top]
  exact_mod_cast Block.eight hn

end Net

end CommonGraphs

end
end CommutingLifts
