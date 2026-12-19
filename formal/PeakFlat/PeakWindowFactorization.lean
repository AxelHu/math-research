import PeakFlat.FiniteTransferPartition
import PeakFlat.PeakWindows
import Mathlib.Data.Finset.Sort

/-! The windows built from the sorted centers factor the entire
finite prefix, with one factor per selected peak. -/
noncomputable section
namespace PeakFlat.PeakWindowFactorization
open PeakFlat.PeakWindows PeakFlat.FiniteTransferPartition PeakFlat.LabeledPhaseTransfer
  PeakFlat.FiniteTransferResidual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def windowOps (A : ℕ→X→L[ℂ] X) (D N t : ℕ) (l : List ℕ) : List (X→L[ℂ] X) :=
  (windows D N t l).map (fun w=>products A w.start (w.stop-w.start))

theorem window_ops_length (A : ℕ→X→L[ℂ] X) (D N t : ℕ) (l : List ℕ) :
    (windowOps A D N t l).length=l.length := by rw [windowOps,List.length_map,windows_length]

theorem window_ops_are_blocks (A : ℕ→X→L[ℂ] X) (D N t : ℕ) (l : List ℕ)
    (hs : l.Pairwise (·<·)) (hStart : ∀ j∈l,t≤j*D) (hEnd : ∀ j∈l,(j+1)*D≤N)
    (ht : t≤N) :
    windowOps A D N t l=blocks A t ((windows D N t l).map (fun b=>b.stop-b.start)) := by
  induction l generalizing t with
  | nil => rfl
  | cons j l ih =>
      obtain ⟨hJ,hSorted⟩ := List.pairwise_cons.mp hs
      let e := l.head?.elim N (·*D)
      have hte : t≤e := by
        cases l with
        | nil => exact ht
        | cons k ks => exact hStart k (List.mem_cons_of_mem _ List.mem_cons_self)
      have heN : e≤N := by
        cases l with
        | nil => exact le_rfl
        | cons k ks => exact (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans (hEnd k (List.mem_cons_of_mem _ List.mem_cons_self))
      have hNext (k : ℕ) (hk : k∈l) : e≤k*D := by
        cases l with
        | nil => simp at hk
        | cons m ms =>
            change m*D≤k*D
            rcases List.mem_cons.mp hk with he|he
            · subst k; exact le_rfl
            · exact Nat.mul_le_mul_right _ ((List.pairwise_cons.mp hSorted).1 k he).le
      change products A t (e-t)::windowOps A D N e l =
        products A t (e-t)::blocks A (t+(e-t)) ((windows D N e l).map (fun b=>b.stop-b.start))
      rw [show t+(e-t)=e by omega,ih e hSorted hNext (fun k hk=>hEnd k (List.mem_cons_of_mem _ hk)) heN]

theorem window_ops_exact (A : ℕ→X→L[ℂ] X) (D N t : ℕ) (l : List ℕ) (v : X)
    (hs : l.Pairwise (·<·)) (hStart : ∀ j∈l,t≤j*D) (hEnd : ∀ j∈l,(j+1)*D≤N)
    (ht : t≤N) (hne : l≠[]) :
    (windowOps A D N t l).foldr (fun M x=>M x) v=products A t (N-t) v := by
  rw [window_ops_are_blocks A D N t l hs hStart hEnd ht,←blocks_exact,
    windows_lengths_sum D N t l hs hne hStart hEnd]

#print axioms window_ops_exact
end PeakFlat.PeakWindowFactorization
