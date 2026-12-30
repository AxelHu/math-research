module
public import RankTransport.Budgets

/-!
# Sharp upper bounds in every field of characteristic two
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

def pairCount (n : ℕ) : ℝ := n.choose 2

def evenInf (n : ℕ) : ℝ := (1/2 : ℝ)^n * (n + 2)

def evenTwo (n : ℕ) : ℝ := (1/2 : ℝ)^n * (n + 4 * pairCount n / (pairCount n + 1))

def oddMax (n : ℕ) : ℝ := (1/2 : ℝ)^n * (2*n)

lemma three_pairs (n : ℕ) (hn : 3 ≤ n) : 3 ≤ pairCount n := by
  have h : 3 ≤ n.choose 2 :=
    le_trans (by decide : 3 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 hn)
  unfold pairCount
  exact_mod_cast h

lemma tune_clip {z r n h : ℝ} (hh : 3 ≤ h)
    (he : ∀ t : ℝ, 2 ≤ t → t ≤ 3 →
      z * (t-1)^2 ≤ r * (t^2 + n * (t-1)^2 + h * (t-2)^2)) :
    z ≤ r * (n + 4*h/(h+1)) := by
  let t := 2*h/(h-1)
  have hp : 0 < h-1 := by linarith
  have ht : 2 ≤ t := (le_div_iff₀ hp).mpr (by linarith)
  have hu : t ≤ 3 := (div_le_iff₀ hp).mpr (by linarith)
  apply le_of_mul_le_mul_right _ (pow_pos (by linarith : 0 < t-1) 2)
  refine (he t ht hu).trans_eq ?_
  unfold t
  have hh' : 0 < h+1 := by linarith
  field_simp
  ring

lemma evenInf_gap (n : ℕ) (hn : 3 ≤ n) : evenInf n < oddMax n := by
  unfold evenInf oddMax
  exact mul_lt_mul_of_pos_left (by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn])
    (by positivity)

lemma evenTwo_gap (n : ℕ) (hn : 4 ≤ n) : evenTwo n < oddMax n := by
  have hh := three_pairs n (by omega)
  have hc : 4 * pairCount n / (pairCount n + 1) < 4 :=
    (div_lt_iff₀ (by linarith : 0 < pairCount n + 1)).mpr (by linarith)
  unfold evenTwo oddMax
  exact mul_lt_mul_of_pos_left (by linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn])
    (by positivity)

namespace Comparison

variable {K Ω R C J : Type*} [Field K] [Fintype K] [Fintype Ω]
  [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

variable (L : Comparison K Ω R C Y)


omit [Fintype K] [Fintype R] [Fintype C] in
lemma clipped_cost (S : Finset R) (n : ℕ) (hS : S.card = n)
    (hb : ∀ r ∈ S, L.b r ≤ 1 / n) (t : ℝ) :
    t - 1 ≤ ∑ x, L.μ x * clipped t (L.sampleBits S x) := by
  refine tested_mean L.μ _ L.μ_nn L.μ_total (fun i => ?_) t
  rw [Fintype.card_coe,hS]
  exact (L.sample_error S i).trans (hb i.val i.property)

variable [CharP K 2]

theorem even_inf_upper {z : ℝ} (hc : capBudget L.μ L.ν z) (n : ℕ)
    (hr : n ≤ rankAt L.matrix L.b L.s (1/n) (1/2)) : z ≤ evenInf n := by
  obtain ⟨S,hS,hb,hs⟩ := L.choose_observations _ n hr
  have he := L.clipped_cost S n hS hb 2
  have hu := L.fair_dominates S hs _ (clip_smaller 2)
  rw [mean_clip,Fintype.card_coe,hS] at hu
  refine le_trans ?_ ((cap_test hc _ (fun x => clip_nn _ _)).trans hu)
  exact le_mul_of_one_le_right hc.1 (by linarith)

theorem even_two_upper {z : ℝ} (hc : quadraticBudget L.μ L.ν z) (n : ℕ) (hn : 3 ≤ n)
    (hr : n ≤ rankAt L.matrix L.b L.s (1/n) (1/2)) : z ≤ evenTwo n := by
  obtain ⟨S,hS,hb,hs⟩ := L.choose_observations _ n hr
  apply tune_clip (three_pairs n hn)
  intro t ht hu
  have he := L.clipped_cost S n hS hb t
  have hd := L.fair_dominates S hs _ (sq_clip_smaller t)
  rw [mean_sq_clip _ _ ht hu,Fintype.card_coe,hS] at hd
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) he 2) hc.1).trans
    ((quadratic_test hc L.ν_nn _).trans hd)

end Comparison

end
end PhasePrices.RankTransport
