import MultiplicativeConvolutions.ActualRenewalState

/-! At fixed time both delays and signed affine multipliers of the
actual stopped state are determined by finite letter multiplicities.
The number of reachable states is polynomial in the stopping bound. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteClockStateCounts
open Set Finset
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open scoped Classical

variable {m : ℕ}

def counts (x : ℕ→Fin m) (N : ℕ) (j : Fin m) :
    ℕ := ((Finset.range N).filter (fun k=>x k=j)).card

theorem counts_le (x : ℕ→Fin m) (N : ℕ) (j : Fin m) : counts x N j≤N := by
  exact (Finset.card_le_card (Finset.filter_subset (fun k=>x k=j) (Finset.range N))).trans_eq (Finset.card_range N)

theorem elapsed_by_counts (d : Fin m→ℝ) (x : ℕ→Fin m) (N : ℕ) :
    elapsed d x N=∑ j,(counts x N j:ℝ)*d j := by
  have H := (Finset.sum_fiberwise' (Finset.range N) x d).symm
  simpa only [elapsed,counts,Finset.sum_const,nsmul_eq_mul] using H

theorem slope_by_counts (s : Fin m→ℝ) (x : ℕ→Fin m) (N : ℕ) :
    prefixSlope s x N=∏ j,(s j)^(counts x N j) := by
  have H := (Finset.prod_fiberwise' (Finset.range N) x s).symm
  simpa only [prefixSlope,counts,Finset.prod_const] using H

variable {I : Type*} [Fintype I] {n : I→ℕ}

def stateFromCounts (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (c : State I)
    (v : ∀ i,Fin (n i)→ℕ) (i : I) : ℝ×ℝ :=
  ((c i).1+(∑ j,(v i j:ℝ)*clockDuration (s i) j)-t,
    Real.exp t*(c i).2*(∏ j,(s i j)^(v i j)))

def possibleStates (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (c : State I) (K : ℕ) : Finset (State I) :=
  (Finset.univ : Finset (∀ i,Fin (n i)→Fin (K+1))).image
    (fun v=>stateFromCounts s t c (fun i j=>v i j))

theorem advance_in_possibleStates (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ) (c : State I) (K : ℕ)
    (hK : ∀ i,t-(c i).1≤(K:ℝ)*a) (x : Path n) :
    advance s ha hA t c x∈possibleStates s t c K := by
  let v (i : I) (j : Fin (n i)) : ℕ := counts (x i) (stateCut s ha hA t c x i) j
  have hn (i : I) : stateCut s ha hA t c x i≤K :=
    firstCut_bound (clockDuration (s i)) ha (hA i) (x i) (t-(c i).1) K (hK i)
  have hv (i : I) (j : Fin (n i)) : v i j≤K := (counts_le _ _ _).trans (hn i)
  let e (i : I) (j : Fin (n i)) : Fin (K+1) := ⟨v i j,Nat.lt_succ_of_le (hv i j)⟩
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  funext i
  simp only [stateFromCounts,e,advance,v,elapsed_by_counts,slope_by_counts]

theorem possibleStates_card (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (c : State I) (K : ℕ) :
    (possibleStates s t c K).card≤(K+1)^(∑ i,n i) := by
  calc
    _ ≤ (Finset.univ : Finset (∀ i,Fin (n i)→Fin (K+1))).card :=
      Finset.card_image_le
    _ = _ := by
      simp only [Finset.card_univ,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,
        Finset.prod_pow_eq_pow_sum]

end MultiplicativeConvolutions.FiniteClockStateCounts
