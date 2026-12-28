module
public import CommutingLifts.CommonGraphsKept

/-!
# Conditioned one-block histograms determine matching counts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {n k : ℕ}

theorem Full.block {P : Bag (Fin n) R} (h : Full P k) (U : Finset (Fin n)) (d : ℕ) :
    P.mass (fun G => hit (G.size U) d) =
    ((profile (complete n) k (keep U)).coeff d : R) := by
  simpa only [observe_keep] using h.coeff (keep U) d

theorem Full.top {P : Bag (Fin n) R} (h : Full P k) (d : ℕ) :
    P.mass (fun G => hit (G.size univ) d) =
    ((profile (complete n) k (one n)).coeff d : R) := by
  simpa only [observe_one] using h.coeff (one n) d

theorem Full.transfer {P Q : Bag (Fin n) R} (h : Full P k) (g : Full Q k)
    (F : ℕ → ℕ) : P.Same Q (fun G => F (G.size univ)) := by
  let w : Stat (Fin n) := fun G => G.size univ
  let b := fun A : Bag (Fin n) R => ∑ i : A.I, w (A.graph i)
  have aux (A : Bag (Fin n) R) (i : A.I) : w (A.graph i) ≤ b A :=
    single_le_sum (f := fun j => w (A.graph j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hp : ∀ i, w (P.graph i) ≤ b P + b Q :=
    fun i => le_trans (aux P i) (Nat.le_add_right _ _)
  have hq : ∀ i, w (Q.graph i) ≤ b P + b Q :=
    fun i => le_trans (aux Q i) (Nat.le_add_left _ _)
  let u : Stat (Fin n) := fun _ => 1
  have ha := P.supported w u hp F
  have hb := Q.supported w u hq F
  simp only [u,mul_one] at ha hb
  unfold Bag.Same
  refine ha.trans (Eq.trans ?_ hb.symm)
  exact sum_congr rfl fun j _ => congrArg _ (h.equal_blocks g univ j)

def testPairs (G : Net (Fin n)) (F : ℕ → ℕ) :=
  G.runEdges univ (fun x y => F (G.size (drop univ x y)))

theorem test_pairs_total (P : Bag (Fin n) R) (F : ℕ → ℕ) :
    P.mass (fun G => G.testPairs F) = ∑ e ∈ Cuts.edgePairs (univ (α := Fin n)),
      P.mass (fun G => if G.Adj e.1 e.2 then F (G.size (drop univ e.1 e.2)) else 0) := by
  rw [← Bag.mass_total]
  apply Bag.congr_mass
  intro i
  unfold testPairs runEdges Cuts.edgePairs
  rw [sum_filter, sum_product]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [ite_and]

theorem Full.joint {P Q : Bag (Fin (n+2)) R} (h : Full P (k+1)) (g : Full Q (k+1))
    (F : ℕ → ℕ) : P.Same Q (fun G => G.testPairs F) := by
  rw [Bag.Same,test_pairs_total,test_pairs_total]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨σ,hσ,ha,hb⟩ := extraction (Cuts.in_pairs.mp he).2.2
  have eq := (h.after hσ).transfer (g.after hσ) F
  rwa [Bag.Same,pull_mass,pull_mass,ha,hb] at eq

theorem Full.twin {P Q : Bag (Fin (n+2)) R} (h : Full P (k+1)) (g : Full Q (k+1)) :
    Twin P Q univ :=
  ⟨h.transfer g (fun _ => 1),h.transfer g id,h.joint g id,
    fun U _ => h.equal_blocks g U⟩

end Net

end CommonGraphs

end
end CommutingLifts
