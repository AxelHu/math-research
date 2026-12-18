import SemifieldMarkers.FourierMixing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

namespace SemifieldMarkers.CorrelationTools

open Finset MvPolynomial
open scoped BigOperators
open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

theorem roots_count {r : ℕ} (hr : 0 < r)
    (P : MvPolynomial (Fin r) k) (hP : P ≠ 0) :
    ((univ : Finset (Fin r → k)).filter (fun x => eval x P=0)).card ≤
      P.totalDegree * (Fintype.card k)^(r-1) := by
  classical
  let R := (univ : Finset (Fin r → k)).filter (fun x => eval x P=0)
  let N := Fintype.card k
  have hN : 0 < (N:ℚ≥0) := Nat.cast_pos.mpr Fintype.card_pos
  have h : (R.card : ℚ≥0) / (N:ℚ≥0)^r ≤ (P.totalDegree:ℚ≥0)/N := by
    simpa only [R,N,Finset.card_univ,Fintype.piFinset_univ] using
      schwartz_zippel_totalDegree hP (Finset.univ : Finset k)
  have haux := (div_le_iff₀ (pow_pos hN _)).mp h
  have hpow : (N:ℚ≥0)^r = (N:ℚ≥0)^(r-1)*N := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r from hr),pow_succ]
  rw [hpow,mul_left_comm,div_mul_cancel₀ _ hN.ne'] at haux
  exact_mod_cast (show (R.card : ℚ≥0) ≤ P.totalDegree * (N:ℚ≥0)^(r-1) from by simpa only [mul_comm] using haux)

/-- The actual argument after the movement lemma: a shared numerator
coefficient vanishes after clearing one nonzero denominator. -/
theorem rational_bad_count {r : ℕ} (hr : 0 < r) {ι : Type*}
    (c : ι → Fin r → k) (hc : Function.Injective c) (B : Finset ι)
    (P Q : MvPolynomial (Fin r) k) (w : k) (D : ℕ)
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) (hvar : P-C w*Q ≠ 0)
    (hDen : ∀ i ∈ B, eval (c i) Q ≠ 0)
    (hRat : ∀ i ∈ B, eval (c i) P / eval (c i) Q = w) :
    B.card ≤ D * (Fintype.card k)^(r-1) := by
  classical
  let R := (univ : Finset (Fin r → k)).filter (fun x => eval x (P-C w*Q)=0)
  have hsub : B.image c ⊆ R := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    change c i ∈ (univ : Finset (Fin r → k)).filter (fun x => eval x (P-C w*Q)=0)
    rw [Finset.mem_filter_univ,map_sub,map_mul,eval_C,sub_eq_zero]
    exact (div_eq_iff (hDen i hi)).mp (hRat i hi)
  have hdeg : (P-C w*Q).totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (max_le hP
      ((totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hQ)))
  calc
    B.card = (B.image c).card := (Finset.card_image_of_injective _ hc).symm
    _ ≤ R.card := Finset.card_le_card hsub
    _ ≤ (P-C w*Q).totalDegree * (Fintype.card k)^(r-1) := roots_count hr _ hvar
    _ ≤ _ := Nat.mul_le_mul_right _ hdeg

section Characters

variable {V X : Type*} [AddCommGroup V] [AddCommGroup X] [Fintype V] [Fintype X]

omit [Fintype X] in
/-- A nontrivial character of a surjective affine functional sums to
zero. In the affine-filter setting, this replaces the Weil estimate. -/
theorem affine_char_zero (χ : AddChar X ℂ) (hχ : χ ≠ 0)
    (L : V →+ X) (hL : Function.Surjective L) (b : X) :
    (∑ v, χ (L v+b)) = 0 := by
  classical
  let ψ := χ.compAddMonoidHom L
  have hψ : ψ ≠ 0 := by
    intro hz
    apply hχ
    ext x
    obtain ⟨v,rfl⟩ := hL x
    exact congrArg (fun a : AddChar V ℂ => a v) hz
  have hsum : (∑ v, ψ v) = 0 := by simp [AddChar.sum_eq_ite,hψ]
  calc
    _ = (∑ v, ψ v) * χ b := by
      rw [Finset.sum_mul]
      simp only [ψ,AddChar.map_add_eq_mul]
      rfl
    _ = 0 := by rw [hsum,zero_mul]

end Characters

end SemifieldMarkers.CorrelationTools
