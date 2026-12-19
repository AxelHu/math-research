import PeakCoeff.TwoLayerExpansion

/-! Absolute expansion of the product over an arbitrary number of two-layer blocks. -/

noncomputable section
namespace PeakCoeff
open Complex Finset

theorem word_multiply {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) (n : ℕ)
    (f : Fin n → ι → ℂ) (z : Fin n → ℂ)
    (hf : ∀ j, HasSum (f j) (z j)) (hn : ∀ j k, ‖f j k‖ = w k) :
    HasSum (fun a : Fin n → ι => ∏ j, f j (a j)) (∏ j, z j) := by
  induction n with
  | zero =>
    simpa only [Fin.prod_univ_zero] using
      (hasSum_unique (fun a : Fin 0 → ι => ∏ j, f j (a j)))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ι)
    rw [← e.hasSum_iff, Fin.prod_univ_succ]
    have h := ih (fun j => f j.succ) (fun j => z j.succ)
      (fun j => hf j.succ) (fun j => hn j.succ)
    have h0 : Summable (fun k => ‖f 0 k‖) := by simp only [hn]; exact hs
    have h1 : Summable (fun a : Fin n → ι => ‖∏ j : Fin n, f j.succ (a j)‖) := by
      simp only [norm_prod,hn]
      exact (word_total w hw hs n).summable
    have hp := (hf 0).mul h (summable_mul_of_summable_norm (f:=f 0)
      (g:=fun a : Fin n → ι => ∏ j : Fin n, f j.succ (a j)) h0 h1)
    simpa only [Function.comp_def,Fin.prod_univ_succ,e,
      Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ] using hp

def wordIndex {n : ℕ} (a : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, (9:ℤ)^(i:ℕ) * a i

theorem wave_multiply {n : ℕ} (a : Fin n → ℤ) (x : ℝ) :
    (∏ i : Fin n, wave (a i) (9^(i:ℕ)*x)) = wave (wordIndex a) x := by
  unfold wave wordIndex
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul]
  exact sum_congr rfl (fun i _ => by ring)

def wordCoeff (t ω : ℝ) {n : ℕ} (a : Fin n → ℤ) : ℂ :=
  ∏ i, shiftedPair (cosineCoeff t) ω (a i)

theorem wordCoeff_norm_sum {t : ℝ} (ht : 0 < t) (ω : ℝ) (n : ℕ) :
    Summable (fun a : Fin n → ℤ => ‖wordCoeff t ω a‖) := by
  simp only [wordCoeff,norm_prod]
  exact (word_total _ (fun _ => norm_nonneg _) (shiftedPair_norm_sum ht ω) n).summable

def layers (t ω : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i : Fin n, twoLayer t ω (9^(i:ℕ)*x)

theorem layers_expansion {t : ℝ} (ht : 0 < t) (ω : ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun a : Fin n → ℤ => wordCoeff t ω a * wave (wordIndex a) x)
      (layers t ω n x : ℂ) := by
  unfold layers
  rw [Complex.ofReal_prod]
  have h := word_multiply _ (fun _ => norm_nonneg _) (shiftedPair_norm_sum ht ω) n
    (fun i j => shiftedPair (cosineCoeff t) ω j * wave j (9^(i:ℕ)*x))
    (fun i => (twoLayer t ω (9^(i:ℕ)*x) : ℂ))
    (fun i => twoLayer_expansion ht ω _) (fun i j => by rw [norm_mul,wave_norm,mul_one])
  refine h.congr_fun (fun a => ?_)
  rw [prod_mul_distrib, wave_multiply, wordCoeff]

end PeakCoeff
