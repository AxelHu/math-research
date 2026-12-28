module
public import CommutingLifts.CommonGraphsSmall

/-!
# Summing the labelled profile observations over blocks, pairs and vertices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {n k : ℕ} {P : Bag (Fin n) R}

theorem Full.total (h : Full P (k+1)) :
    P.mass (fun _ => 1) = (n.choose (k+1) : R) - n.choose k := by
  have e := h.coeff (discrete n) 0
  rw [Block.total,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at e
  simp only [observe_sep] at e
  exact e

theorem Full.observed (h : Full P k) (m d : ℕ) (z : ℤ)
    (hz : ∀ U : Finset (Fin n), U.card = m →
      (profile (complete n) k (keep U)).coeff d = z) :
    P.mass (fun G => G.freq univ m d) = n.choose m * (z : R) := by
  simp only [freq_sum]
  rw [P.mass_total]
  calc
    _ = ∑ _ ∈ (univ (α:=Fin n)).powersetCard m, (z:R) :=
      sum_congr rfl fun U hU => by rw [h.block,hz U (mem_powersetCard.mp hU).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

theorem Full.removing (h : Full P k) (hn : 1 ≤ n) (d : ℕ) (z : ℤ)
    (hz : ∀ U : Finset (Fin n), U.card+1 = n →
      (profile (complete n) k (keep U)).coeff d = z) :
    P.mass (fun G => G.removed univ d) = n * (z : R) := by
  simp only [sum_removed]
  change P.mass (fun G => ∑ x : Fin n, hit (G.size (univ.erase x)) d) = _
  rw [P.mass_total]
  calc
    _ = ∑ _ : Fin n, (z:R) :=
      sum_congr rfl fun x _ => by
        rw [h.block,hz _ (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
                             omega)]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem Full.deleted (h : Full P 3) (hn : 7 ≤ n) :
    P.mass (fun G => G.removed univ 2) = n ∧
    P.mass (fun G => G.removed univ 3) = n * (2:R) := by
  constructor
  · simpa using h.removing (by omega) 2 1 (fun _ e => (Block.singly e hn).1)
  simpa using h.removing (by omega) 3 2 (fun _ e => (Block.singly e hn).2)

theorem pair_count (n : ℕ) : (Cuts.edgePairs (univ (α := Fin n))).card = n.choose 2 := by
  have e : (Cuts.edgePairs (univ (α := Fin n))).card = (Cuts.level n 2).card := by
    refine card_bij (fun p _ => {p.1,p.2}) (fun p h => ?_) (fun p hp u hu eq => ?_)
      (fun S h => ?_)
    · simp [show p.1 ≠ p.2 from (Cuts.in_pairs.mp h).2.2.ne]
    · obtain ⟨e,f⟩ := Cuts.pair_inj (Cuts.in_pairs.mp hp).2.2 (Cuts.in_pairs.mp hu).2.2 eq
      exact Prod.ext e f
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (Cuts.level_iff.mp h)
    rcases lt_or_gt_of_ne hij with t|t
    · exact ⟨(i,j),by simp [t],rfl⟩
    exact ⟨(j,i),by simp [t],insert_comm j i ∅⟩
  simpa [Cuts.level,card_powersetCard] using e

theorem Full.marking (h : Full P 3) (hn : 6 ≤ n) :
    P.mass (fun G => G.marked univ 2) = n.choose 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  let F := fun i => hit i 2
  change P.mass (fun G => G.testPairs F) = _
  rw [test_pairs_total,← pair_count]
  conv_rhs => rw [← nsmul_one,← sum_const]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨σ,hσ,hx,hy⟩ := extraction (Cuts.in_pairs.mp he).2.2
  have ht := (h.after (k:=2) hσ).top 2
  rw [Block.low_two (by omega),Int.cast_one] at ht
  change (P.kept σ).mass (fun G => F (G.size univ)) = 1 at ht
  rwa [pull_mass,hx,hy] at ht

theorem Full.sizes (h : Full P 3) (hn : 7 ≤ n) :
    P.mass (fun G => hit (G.size univ) 3) = 1 ∧
    P.mass (fun G => hit (G.size univ) 4) = 1 := by
  obtain ⟨h₃,h₄⟩ := Block.low_three hn
  rw [h.top,h.top,h₃,h₄,Int.cast_one]
  exact ⟨rfl,rfl⟩

end Net

end CommonGraphs

end
end CommutingLifts
