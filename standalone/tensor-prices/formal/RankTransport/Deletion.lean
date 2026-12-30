module
public import RankTransport.Even
public import RankTransport.Integral

/-!
# Upper bounds valid in every characteristic via one-row deletions
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

variable {R Ω : Type*}

def omissions (S : Finset R) (g : Ω → R → Prop) (x : Ω) :=
  ∑ r ∈ S, if ∀ i ∈ S.erase r, g x i then (1 : ℝ) else 0

def restrictBits (S : Finset R) (g : Ω → R → Prop) :=
  word (fun x (i : S) => g x i.val)

lemma nonzero_bit (S : Finset R) (g : Ω → R → Prop) (x : Ω) (i : S) :
    i ∈ ones (restrictBits S g x) ↔ ¬ g x i.val := by
  by_cases h : g x i.val <;> simp [restrictBits,mem_ones,word,h]

lemma deletion_point (S : Finset R) (g : Ω → R → Prop) (x : Ω) (k : ℕ)
    (hk : 0 < k) (hs : (2 : ℝ)^k ≤ S.card) :
    (clipped 2 (restrictBits S g x)) ^ k ≤ omissions S g x := by
  have hn (r) (_ : r ∈ S) :
      0 ≤ (if ∀ i ∈ S.erase r, g x i then (1 : ℝ) else 0) := by
    split <;> norm_num
  unfold clipped
  rcases Nat.eq_zero_or_pos (ones (restrictBits S g x)).card with h|h
  · have he (r : R) : ∀ i ∈ S.erase r, g x i := by
      intro i hi
      by_contra hy
      have hp : 0 < (ones (restrictBits S g x)).card := card_pos.mpr
        ⟨⟨i,(mem_erase.mp hi).2⟩, (nonzero_bit _ _ _ _).mpr hy⟩
      omega
    have heq : omissions S g x = ∑ _i ∈ S, (1 : ℝ) :=
      sum_congr rfl fun r _ => ite_eq_left (he r)
    rw [heq]
    simpa [h] using hs
  rcases Nat.eq_or_lt_of_le h with he|he
  · obtain ⟨i,hi⟩ := card_eq_one.mp he.symm
    have hg : ∀ r ∈ S.erase i.val, g x r := by
      intro r hr
      by_contra hnot
      let j : S := ⟨r,(mem_erase.mp hr).2⟩
      have hj : j ∈ ones (restrictBits S g x) := (nonzero_bit _ _ _ _).mpr hnot
      rw [hi,mem_singleton] at hj
      exact (mem_erase.mp hr).1 (congrArg Subtype.val hj)
    unfold omissions
    refine le_trans ?_ (single_le_sum hn i.property)
    rw [← he,ite_eq_left hg]
    norm_num
  have h2 : (2 : ℝ) ≤ (ones (restrictBits S g x)).card := by exact_mod_cast he
  rw [max_eq_right (sub_nonpos.mpr h2), zero_pow hk.ne']
  exact sum_nonneg hn

variable [Fintype Ω]

lemma deletion_average (P : Ω → ℝ) (g : Ω → R → Prop) (S : Finset R) :
    (∑ x, P x * omissions S g x) = ∑ i ∈ S, hits P g (S.erase i) := by
  simp only [omissions,mul_sum,mul_ite,mul_one,mul_zero,hits]
  rw [sum_comm]

namespace Comparison

variable {K C J : Type*} [Field K] [Fintype K]
  [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

variable (L : Comparison K Ω R C Y)

lemma erased_moment (S : Finset R) (hs : ∀ r ∈ S, 1/2 ≤ L.score r)
    (k : ℕ) (hk : 0 < k) (hn : (2 : ℝ)^k ≤ S.card) :
    (∑ x, L.ν x * clipped 2 (L.sampleBits S x) ^ k) ≤ oddMax S.card := by
  have hv (r) (hr : r ∈ S) : L.score r = 1/2 :=
    le_antisymm (strength_bound L.matrix _ _ _ L.s_bound) (hs r hr)
  have hj (r) (hr : r ∈ S) : hits L.ν L.good (S.erase r) ≤ 2 * (1/2 : ℝ)^S.card := by
    have hh := L.joint_success (S.erase r) (fun i hi =>
      lt_of_lt_of_le (by norm_num) (hs i (mem_erase.mp hi).2))
    refine hh.trans_eq ?_
    have he : (∏ i ∈ S.erase r, (1 - L.score i)) = ∏ _i ∈ S.erase r, (1/2 : ℝ) := by
      refine prod_congr rfl fun i hi => ?_
      rw [hv i (mem_erase.mp hi).2]
      norm_num
    rw [he,prod_const,card_erase_of_mem hr]
    have hp := card_pos.mpr (show S.Nonempty from ⟨r,hr⟩)
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [he,pow_succ]
    simp only [Nat.succ_sub_one]
    ring
  refine le_trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (deletion_point S L.good x k hk hn) (L.ν_nn x)) ?_
  rw [deletion_average]
  refine (sum_le_sum hj).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,oddMax]
  ring

theorem all_inf_upper {z : ℝ} (hc : capBudget L.μ L.ν z) (n : ℕ) (hn : 2 ≤ n)
    (hr : n ≤ rankAt L.matrix L.b L.s (1/n) (1/2)) : z ≤ oddMax n := by
  obtain ⟨S,hS,hb,hs⟩ := L.choose_observations _ n hr
  have he := L.clipped_cost S n hS hb 2
  have ht := L.erased_moment S hs 1 (by decide) (by rw [hS,pow_one];exact_mod_cast hn)
  simp only [pow_one,hS] at ht
  exact (le_mul_of_one_le_right hc.1 (by linarith : (1 : ℝ) ≤
    ∑ x, L.μ x * clipped 2 (L.sampleBits S x))).trans
    ((cap_test hc _ (fun x => clip_nn _ _)).trans ht)

theorem all_two_upper {z : ℝ} (hc : quadraticBudget L.μ L.ν z) (n : ℕ) (hn : 4 ≤ n)
    (hr : n ≤ rankAt L.matrix L.b L.s (1/n) (1/2)) : z ≤ oddMax n := by
  obtain ⟨S,hS,hb,hs⟩ := L.choose_observations _ n hr
  have he := L.clipped_cost S n hS hb 2
  have ht := L.erased_moment S hs 2 (by decide)
    (by rw [hS];norm_num;exact_mod_cast hn)
  rw [hS] at ht
  have hu : (1 : ℝ) ≤ ∑ x, L.μ x * clipped 2 (L.sampleBits S x) := by linarith
  exact (le_mul_of_one_le_right hc.1 (one_le_pow₀ hu)).trans
    ((quadratic_test hc L.ν_nn _).trans ht)

end Comparison

end
end PhasePrices.RankTransport
