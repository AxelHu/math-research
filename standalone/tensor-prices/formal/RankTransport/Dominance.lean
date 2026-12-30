module
public import RankTransport.Independent
public import RankTransport.Upper

/-!
# All decreasing tests at the fair-input threshold
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

namespace Comparison

variable {K Ω R C J : Type*} [Field K] [Fintype K] [Fintype Ω]
  [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

variable (L : Comparison K Ω R C Y)

def sampleBits (S : Finset R) := word (fun x (r : S) => L.good x r.val)

omit [Fintype K] [Fintype C] [Fintype R] in
lemma sample_error (S : Finset R) (i : S) :
    meanBit L.μ (L.sampleBits S) i ≤ L.b i.val := by
  rw [sampleBits,mean_word]
  refine le_trans (le_of_eq ?_) (L.error _)
  refine sum_congr rfl fun x _ => ?_
  unfold good; congr 1

omit [Fintype K] [Fintype C] [Fintype R] in
lemma push_test (S : Finset R) (F : (S → Bool) → ℝ) :
    (∑ x, L.ν x * F (L.sampleBits S x)) =
    ∑ y : (j : J) → Y j, massAt L.P y *
      F (failed (-L.goal S + ∑ j, L.project S j (y j))) := by
  let G (a : R → K) := F (failed (fun i : S => a i.val - L.target i.val))
  have he (x : Ω) : F (L.sampleBits S x) = G (L.obs x) := by
    unfold G
    congr 1
    funext i
    by_cases h : L.obs x i.val = L.target i.val <;>
      simp [sampleBits,word,good,h,failed,sub_eq_zero]
  simp only [he]
  rw [L.push G]
  refine sum_congr rfl fun y _ => ?_
  unfold G
  congr 3
  funext r
  simp only [Pi.add_apply,Finset.sum_apply,Pi.neg_apply,goal,project]
  abel

theorem fair_dominates [CharP K 2] (S : Finset R) (h : ∀ r ∈ S, 1/2 ≤ L.score r)
    (F : (S → Bool) → ℝ) (hF : smaller F) :
    (∑ x, L.ν x * F (L.sampleBits S x)) ≤ fairAverage F := by
  obtain ⟨g,hg,hi⟩ := match_subset L.matrix L.b L.s S
    (fun r hr => lt_of_lt_of_le (by norm_num) (h r hr))
  have hs (i : S) : 1/2 ≤ L.s (g i) := (h _ i.property).trans (hg i)
  rw [L.push_test]
  exact independent_fair_upper L.P (L.project S) (fun i : S => L.slot (g i))
    (fun i => L.u (g i)) (fun i => L.v (g i)) L.p_nn L.p_total
    (fun i => (hs i).trans (L.at_u _)) (fun i => (hs i).trans (L.at_v _))
    (fun i => L.different (g i)) hi _ F hF

omit [Fintype K] in
lemma choose_observations (p : ℝ) (n : ℕ)
    (hr : n ≤ rankAt L.matrix L.b L.s p (1/2)) :
    ∃ S : Finset R, S.card = n ∧ (∀ r ∈ S, L.b r ≤ p) ∧ ∀ r ∈ S, 1/2 ≤ L.score r := by
  rw [rank_profile _ _ _ _ _ (by norm_num)] at hr
  obtain ⟨S,hS,hn⟩ := exists_subset_card_eq hr
  exact ⟨S, hn, fun i hi => (mem_filter.mp (hS hi)).2.1, fun i hi => (mem_filter.mp (hS hi)).2.2⟩

end Comparison

end
end PhasePrices.RankTransport
