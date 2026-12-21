import PairedEntropy.Code

/-! A selected alphabet is charged by its own size. Only one bit and the omitted mass are lost. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype K] (ν : Law Ω)

theorem subset_entropy (g : Ω → K) (A S : Finset K) {D : ℝ} (hd : 0 ≤ D)
    (hs : ∀ x, 0 < ν.w x → g x ∈ S) (hc : (S.card:ℝ) ≤ exp D) :
    entropy ν g ≤ log 2 + log (size A) + D * ν.mass (fun x => g x ∉ A) := by
  let q i := (allot A i + allot S i)/2
  let c i := log 2 + log (size A) + D * mark (i ∉ A)
  have hn (i) : 0 ≤ q i :=
    div_nonneg (add_nonneg (allot_nonneg _ _) (allot_nonneg _ _)) (by norm_num)
  have hq : ∑ i, q i ≤ 1 := by
    unfold q
    simp only [div_eq_mul_inv, ←sum_mul,sum_add_distrib]
    linarith only [allot_sum A,allot_sum S]
  have hh (x) (hx : 0 < ν.w x) : exp (-c (g x)) ≤ q (g x) := by
    have ha := size_pos A
    have ht := size_pos S
    unfold c q
    by_cases h : g x ∈ A
    · rw [mark,if_neg (not_not.mpr h),mul_zero,add_zero,exp_neg,exp_add,exp_log (by norm_num),
        exp_log ha,mul_inv_rev]
      have he := allot_nonneg S (g x)
      rw [show allot A (g x) = (size A)⁻¹ from if_pos h]
      linarith
    · rw [mark,if_pos h,mul_one,exp_neg,exp_add,exp_add,exp_log (by norm_num),exp_log ha,
        show allot S (g x) = (size S)⁻¹ from if_pos (hs x hx)]
      have hu : size S ≤ size A * exp D :=
        (size_small (one_le_exp_iff.mpr hd) hc).trans
          (le_mul_of_one_le_left (exp_pos D).le (one_size A))
      rw [mul_assoc,mul_inv_rev]
      linarith only [inv_anti₀ ht hu,allot_nonneg A (g x)]
  refine (entropy_code ν g q c hn hh hq).trans_eq ?_
  unfold c
  rw [Law.ev_add, Law.ev_const, Law.ev_scale, Law.ev_indicator]

def children (f : Ω → I) (g : Ω → K) (x : Ω) :=
  reached g (fun y => f y = f x)

def selected (f : Ω → I) (g : Ω → K) (good : Ω → Prop) (x : Ω) :=
  reached g (fun y => f y = f x ∧ good y ∧ 0 < ν.w y)

def branching (f : Ω → I) (g : Ω → K) (D : ℝ) : Prop :=
  ∀ x, ((children f g x).card:ℝ) ≤ exp D

theorem selected_mem {f : Ω → I} {g : Ω → K} {good : Ω → Prop} {x y : Ω}
    (he : f y = f x) (hg : good y) (hy : 0 < ν.w y) :
    g y ∈ selected ν f g good x := mem_reached.mpr ⟨y,⟨he,hg,hy⟩,rfl⟩

theorem selected_small {f : Ω → I} {g : Ω → K} {D : ℝ} (hd : 0 ≤ D)
    (hf : branching f g D) (good : Ω → Prop) (x : Ω) :
    size (selected ν f g good x) ≤ exp D := by
  refine size_small (one_le_exp_iff.mpr hd) (le_trans ?_ (hf x))
  exact_mod_cast card_le_card (reached_mono g
    (A:=fun y => f y = f x ∧ good y ∧ 0 < ν.w y) (B:=fun y => f y = f x) (fun _ h => h.1))

end PairedEntropy
