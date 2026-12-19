import MultiplicativeConvolutions.VariableBadPhaseCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Entropy-style control of the exceptional locations without
rounding the counting asymptotics: for 0 < θ ≤ 1 the number of
subsets of size at most k is at most (1+θ)^n / θ^k. -/
noncomputable section
namespace MultiplicativeConvolutions.SmallBadPatternCount
open Set Finset
open MultiplicativeConvolutions
open MultiplicativeConvolutions.VariableBadPhaseCount

def patterns (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powerset).filter (fun S=>S.card≤k)

theorem mem_patterns {n k : ℕ} (S : Finset (Fin n)) :
    S∈patterns n k ↔ S.card≤k := by simp [patterns]

theorem card_patterns_le_choose_sum (n k : ℕ) :
    (patterns n k).card≤∑ j∈Finset.range (k+1),n.choose j := by
  classical
  let U := (Finset.range (k+1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j)
  have hU : patterns n k⊆U := by
    intro S hS
    refine Finset.mem_biUnion.mpr ⟨S.card,?_,?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_patterns S).mp hS))
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩
  refine (Finset.card_le_card hU).trans ?_
  exact (Finset.card_biUnion_le.trans_eq (by simp [Finset.card_powersetCard]))

theorem small_bad_pattern_weight (n k : ℕ) (hk : k≤n) {θ : ℝ} (hθ0 : 0<θ) (hθ1 : θ≤1) :
    ((patterns n k).card:ℝ)≤(1+θ)^n/θ^k := by
  have h := card_patterns_le_choose_sum n k
  have hC : ((patterns n k).card:ℝ)≤∑ j∈Finset.range (k+1),(n.choose j:ℝ) := by exact_mod_cast h
  have hR : Finset.range (k+1)⊆Finset.range (n+1) := Finset.range_mono (Nat.succ_le_succ hk)
  apply (le_div_iff₀ (pow_pos hθ0 k)).mpr
  calc
    _ ≤ (∑ j∈Finset.range (k+1),(n.choose j:ℝ))*θ^k :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = ∑ j∈Finset.range (k+1),(n.choose j:ℝ)*θ^k := Finset.sum_mul _ _ _
    _ ≤ ∑ j∈Finset.range (k+1),(n.choose j:ℝ)*θ^j :=
      Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hθ0.le hθ1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity)
    _ ≤ ∑ j∈Finset.range (n+1),(n.choose j:ℝ)*θ^j :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun j _ _=>by positivity)
    _ = _ := by
      rw [add_comm (1:ℝ) θ,add_pow]
      exact Finset.sum_congr rfl (fun j _=>by simp only [one_pow,mul_one]; ring)

theorem variable_bad_links_real_bound {n k : ℕ} (hk : k≤n) {ι : Type*} [Fintype ι]
    (v : ι→Fin (n+1)→ℝ) (c : Fin n→ℝ) (A : Fin n→Finset ℤ) (terminal : Finset ℤ)
    (bad : ι→Finset (Fin n)) (hB : ∀ i,(bad i).card≤k)
    (hi : Function.Injective fun i=>round (v i 0))
    (ht : ∀ i,round (v i (Fin.last n))∈terminal)
    (hr : ∀ i j,j∈bad i → correction (c j) (v i j.castSucc) (v i j.succ)∈A j)
    (hz : ∀ i j,j∉bad i → correction (c j) (v i j.castSucc) (v i j.succ)=0)
    (K : ℕ) (hK : 1≤K) (hAK : ∀ j,(A j).card≤K) {θ : ℝ} (hθ0 : 0<θ) (hθ1 : θ≤1) :
    (Fintype.card ι:ℝ)≤(terminal.card:ℝ)*(K:ℝ)^k*((1+θ)^n/θ^k) := by
  have H := variable_bad_link_count v c A terminal (patterns n k) bad
    (fun i=>(mem_patterns _).mpr (hB i)) hi ht hr hz
  have HU (B : Finset (Fin n)) (h : B∈patterns n k) : (∏ j∈B,(A j).card)≤K^k := by
    calc
      _ ≤ ∏ _∈B,K := Finset.prod_le_prod' fun j _=>hAK j
      _ = K^B.card := Finset.prod_const K
      _ ≤ K^k := pow_le_pow_right₀ hK ((mem_patterns B).mp h)
  have HC : (∑ B∈patterns n k,∏ j∈B,(A j).card)≤(patterns n k).card*K^k :=
    (Finset.sum_le_sum HU).trans_eq (by simp)
  have HH : Fintype.card ι≤terminal.card*((patterns n k).card*K^k) :=
    H.trans (Nat.mul_le_mul_left _ HC)
  have HR : (Fintype.card ι:ℝ)≤(terminal.card:ℝ)*((patterns n k).card*(K:ℝ)^k) := by exact_mod_cast HH
  refine HR.trans ?_
  rw [show (terminal.card:ℝ)*((patterns n k).card*(K:ℝ)^k)=
    (terminal.card:ℝ)*(K:ℝ)^k*(patterns n k).card by ring]
  exact mul_le_mul_of_nonneg_left (small_bad_pattern_weight n k hk hθ0 hθ1) (by positivity)

end MultiplicativeConvolutions.SmallBadPatternCount
