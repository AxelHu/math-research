import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! Relative derivative bounds avoid listing the differentiated letters:
if a good factor starts with size t, replacing it by any positive-order
derivative costs at most t⁻¹ per derivative. The product pays the original
t for every good factor and a polynomial in the number of factors. -/
noncomputable section
namespace PeakFlat.ProductDerivativeLoss
open Set Finset Module

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iterated_deriv_product_of_factor_bounds
    (B : Finset I) (f : I→V→ℂ) (a : I→ℝ) (D : ℝ) (hD : 0≤D)
    (hf : ∀ i∈B,ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (f i)) (ha : ∀ i∈B,0≤a i)
    (x : V) (n : ℕ)
    (h : ∀ i∈B,∀ j≤n,‖iteratedFDeriv ℝ j (f i) x‖≤a i*D^j) :
    ‖iteratedFDeriv ℝ n (fun y=>∏ i∈B,f i y) x‖≤(∏ i∈B,a i)*(D*B.card)^n := by
  classical
  induction B using Finset.induction generalizing n with
  | empty =>
    cases n with
    | zero => simp [iteratedFDeriv_zero_eq_comp]
    | succ n => simp [iteratedFDeriv_succ_const]
  | insert i B hi IH =>
    simp only [Finset.prod_insert hi]
    have hBi : ∀ j∈B, j∈insert i B := fun j hj=>mem_insert_of_mem hj
    have hi' := mem_insert_self i B
    have hg : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun y=>∏ j∈B,f j y) :=
      contDiff_prod (fun j hj=>hf j (hBi j hj))
    have hn : (n:WithTop ENat)≤(↑(⊤ : ENat) : WithTop ENat) :=
      WithTop.coe_le_coe.mpr (le_top (a:=(n:ENat)))
    refine (norm_iteratedFDeriv_mul_le (hf i hi') hg x hn).trans ?_
    have hP : 0≤∏ j∈B,a j := Finset.prod_nonneg (fun j hj=>ha j (hBi j hj))
    have hdB : 0≤D*B.card := by positivity
    calc
      _ ≤ ∑ j∈Finset.range (n+1), (n.choose j : ℝ)*(a i*D^j)*
          ((∏ z∈B,a z)*(D*B.card)^(n-j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h₁ := h i hi' j hjn
        have h₂ := IH (fun z hz=>hf z (hBi z hz)) (fun z hz=>ha z (hBi z hz))
          (n-j) (fun z hz m hm=>h z (hBi z hz) m (hm.trans (Nat.sub_le _ _)))
        have hnA : 0≤a i*D^j := mul_nonneg (ha i hi') (pow_nonneg hD _)
        have hnB : 0≤‖iteratedFDeriv ℝ (n-j) (fun y=>∏ z∈B,f z y) x‖ := norm_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
          hnB (mul_nonneg (by positivity) hnA)
      _ = (a i*∏ z∈B,a z)*(D+D*B.card)^n := by
        rw [add_pow,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.card_insert_of_notMem hi,Nat.cast_succ]
        congr 2
        ring

/-- For a good factor the positive-order derivative bound costs only one
factor t⁻¹ per derivative, regardless of how many other factors are good. -/
theorem iterated_deriv_product_loss_on_good
    (B good : Finset I) (hSub : good⊆B)
    (f : I→V→ℂ) {D t : ℝ} (hD : 0≤D) (ht : 0<t) (ht₁ : t≤1)
    (hf : ∀ i∈B,ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (f i))
    (x : V) (n : ℕ)
    (hL : ∀ i∈B,‖f i x‖≤1) (hG : ∀ i∈good,‖f i x‖≤t)
    (hDer : ∀ i∈B,∀ j≤n,0<j→‖iteratedFDeriv ℝ j (f i) x‖≤D^j) :
    ‖iteratedFDeriv ℝ n (fun y=>∏ i∈B,f i y) x‖≤t^good.card*(D/t*B.card)^n := by
  classical
  let a (i : I) : ℝ := if i∈good then t else 1
  have ha (i : I) : 0≤a i := by unfold a; split <;> positivity
  have hD' : 0≤D/t := div_nonneg hD ht.le
  have hCon (i : I) (hi : i∈B) (j : ℕ) (hj : j≤n) :
      ‖iteratedFDeriv ℝ j (f i) x‖≤a i*(D/t)^j := by
    cases j with
    | zero =>
      simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one]
      by_cases h : i∈good
      · simpa [a,h] using hG i h
      · simpa [a,h] using hL i hi
    | succ j =>
      have h₀ := hDer i hi (j+1) hj (Nat.succ_pos j)
      have hT := pow_le_one₀ ht.le ht₁ (n:=j)
      have htP : t^(j+1)≤a i := by
        rw [pow_succ]
        have hK := mul_le_mul_of_nonneg_right hT ht.le
        by_cases hg : i∈good
        · simpa [a,hg] using hK
        · exact ((by simpa only [one_mul] using hK : t^j*t≤t).trans (by simpa [a,hg] using ht₁))
      refine h₀.trans ?_
      rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos ht _)]
      exact mul_le_mul_of_nonneg_right htP (pow_nonneg hD _ ) |>.trans_eq' (mul_comm _ _)
  have hProd : ∏ i∈B,a i=t^good.card := by
    rw [←Finset.prod_filter_mul_prod_filter_not B (fun i=>i∈good) a]
    have hFilter : B.filter (fun i=>i∈good)=good := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hg=>⟨hSub hg,hg⟩⟩
    rw [hFilter]
    have hyes : (∏ i∈good,a i)=t^good.card := by
      simp only [←Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi=>if_pos hi)
    have hno : (∏ i∈B.filter (fun i=>i∉good),a i)=1 :=
      Finset.prod_eq_one (fun i hi=>if_neg (Finset.mem_filter.mp hi).2)
    rw [hyes,hno,mul_one]
  rw [← hProd]
  exact iterated_deriv_product_of_factor_bounds B f a _ hD' hf (fun i _=>ha i) x n hCon

#print axioms iterated_deriv_product_loss_on_good
end PeakFlat.ProductDerivativeLoss
