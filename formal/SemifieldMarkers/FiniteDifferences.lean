import SemifieldMarkers.SquareMovement
import SemifieldMarkers.CorrelationTools
import Mathlib.Algebra.Polynomial.Taylor

namespace SemifieldMarkers.FiniteDifferences

open Finset Polynomial
open scoped BigOperators ComplexConjugate

variable {k : Type*} [Field k] [Fintype k]

noncomputable def diff (p : Polynomial k) (h : k) := p.taylor h-p

omit [Fintype k] in
theorem diff_eval (p : Polynomial k) (h x : k) : (diff p h).eval x = p.eval (x+h)-p.eval x := by
  simp [diff,taylor_eval]

omit [Fintype k] in
theorem eq_linear_of_natDegree_le_one (p : Polynomial k) (h : p.natDegree ≤ 1) :
    p = C (p.coeff 1)*X + C (p.coeff 0) := by
  ext n
  rcases n with _|(_|n)
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n+1+1)]
    simp

omit [Fintype k] in
theorem diff_natDegree (p : Polynomial k) (h : k) (hh : h≠0)
    (hp : 0 < p.natDegree) (hcast : (p.natDegree : k) ≠ 0) :
    (diff p h).natDegree = p.natDegree-1 := by
  let j := p.natDegree-1
  have hj : j+1=p.natDegree := by omega
  have hde : (diff p h).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases he : i=p.natDegree
    · subst i
      rw [diff,coeff_sub,coeff_taylor_natDegree,coeff_natDegree,sub_self]
    · have ht : p.natDegree < i := by omega
      rw [diff,coeff_sub,coeff_eq_zero_of_natDegree_lt ht,
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]),sub_self]
  have hcH : (p.hasseDeriv j).natDegree ≤ 1 := by
    have h := natDegree_hasseDeriv_le p j
    omega
  have hc1 : (p.hasseDeriv j).coeff 1 = (p.natDegree : k)*p.leadingCoeff := by
    rw [hasseDeriv_coeff,add_comm 1 j]
    have hh' : (j+1).choose j = p.natDegree := by
      rw [Nat.choose_succ_self_right,hj]
    rw [hh',hj,coeff_natDegree]
  have hc0 : (p.hasseDeriv j).coeff 0 = p.coeff j := by simp [hasseDeriv_coeff]
  have hc : (diff p h).coeff j = (p.natDegree : k)*p.leadingCoeff*h := by
    rw [diff,coeff_sub,taylor_coeff,eq_linear_of_natDegree_le_one _ hcH,hc1,hc0]
    simp
  have hn : (diff p h).coeff j ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero hcast (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp))) hh
  exact le_antisymm hde (le_natDegree_of_ne_zero hn)

noncomputable def charAverage (χ : AddChar k ℂ) (f : k → k) : ℂ :=
  (∑ x, χ (f x)) / (Fintype.card k : ℂ)

theorem charAverage_bound (χ : AddChar k ℂ) (f : k → k) : ‖charAverage χ f‖ ≤ 1 := by
  classical
  have hN : 0 < (Fintype.card k : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [charAverage,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hN).2
  rw [one_mul]
  calc
    _ ≤ ∑ x, ‖χ (f x)‖ := norm_sum_le _ _
    _ = _ := by simp [AddChar.norm_apply]

theorem shift_square (χ : AddChar k ℂ) (f : k → k) :
    ‖charAverage χ f‖^2 ≤ (∑ h, ‖charAverage χ (fun x => f (x+h)-f x)‖) / (Fintype.card k : ℝ) := by
  classical
  let N : ℝ := Fintype.card k
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hC (x y : k) : χ (x-y) = χ x * conj (χ y) := by
    rw [sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  have hS : (∑ h, ∑ x, χ (f (x+h)-f x)) =
      (∑ z, χ (f z)) * conj (∑ x, χ (f x)) := by
    rw [sum_comm, map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [hC]
    rw [← Finset.sum_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft x) (fun z => χ (f z))
  rw [charAverage,norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_div_iff₀ (pow_pos hN _) hN).2
  change ‖∑ x, χ (f x)‖^2 * N ≤ (∑ h, ‖charAverage χ (fun x => f (x+h)-f x)‖) * N^2
  have hb : ‖∑ x, χ (f x)‖^2 ≤ ∑ h, ‖∑ x, χ (f (x+h)-f x)‖ := by
    have hs := norm_sum_le (univ : Finset k) (fun h => ∑ x, χ (f (x+h)-f x))
    rw [hS,norm_mul,Complex.norm_conj,← pow_two] at hs
    exact hs
  simp only [charAverage,norm_div,Complex.norm_natCast,← Finset.sum_div]
  change _ ≤ (∑ h, ‖∑ x, χ (f (x+h)-f x)‖) / N * N^2
  have he (a : ℝ) : a/N*N^2 = a*N := by field_simp [hN.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right hb hN.le


/-- An elementary bound with the same exponential saving in the
extension degree as that used in the manuscript. The first degree has
zero average; for higher degrees the zero shift costs 1/q. -/
noncomputable def diffLoss (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => Real.sqrt (q⁻¹ + diffLoss q j)

theorem diffLoss_nonneg (q : ℝ) (j : ℕ) : 0 ≤ diffLoss q j := by
  cases j <;> simp [diffLoss,Real.sqrt_nonneg]

theorem linear_average_zero (χ : AddChar k ℂ) (hχ : χ ≠ 0)
    (P : Polynomial k) (hP : P.natDegree=1) :
    charAverage χ P.eval = 0 := by
  let a := P.coeff 1
  have ha : a ≠ 0 := by
    change P.coeff 1 ≠ 0
    rw [← hP,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hP)
  let L : k →+ k :=
    { toFun := fun x => a*x
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hL : Function.Surjective L := by
    intro u
    exact ⟨u/a,by change a*(u/a)=u; rw [mul_comm,div_mul_cancel₀ _ ha]⟩
  have hf : P.eval = fun x => L x+P.coeff 0 := by
    funext x
    nth_rw 1 [eq_linear_of_natDegree_le_one P (hP.le)]
    simp [L,a]
  rw [hf,charAverage,SemifieldMarkers.CorrelationTools.affine_char_zero χ hχ L hL,zero_div]

/-- Elementary differencing for degree below the characteristic.
The required small-characteristic exclusion is stated directly as
nonvanishing of the casts of 1 through the degree. -/
theorem polynomial_average_le (χ : AddChar k ℂ) (hχ : χ≠0) (j : ℕ)
    (P : Polynomial k) (hP : P.natDegree=j+1)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ j+1 → (i:k) ≠ 0) :
    ‖charAverage χ P.eval‖ ≤ diffLoss (Fintype.card k : ℝ) j := by
  classical
  induction j generalizing P with
  | zero =>
    rw [linear_average_zero χ hχ P (by simpa only [zero_add] using hP),norm_zero,diffLoss]
  | succ j ih =>
    let q : ℝ := Fintype.card k
    have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hd (h : k) (hh : h ≠ 0) : ‖charAverage χ (fun x => P.eval (x+h)-P.eval x)‖ ≤ diffLoss q j := by
      have hdeg : (diff P h).natDegree = j+1 := by
        rw [diff_natDegree P h hh (by omega) (hchar _ (by omega) hP.le),hP]
        omega
      have hi := ih (diff P h) hdeg (fun i hi hle => hchar i hi (by omega))
      simpa only [diff_eval] using hi
    have hterm : (∑ h : k, ‖charAverage χ (fun x => P.eval (x+h)-P.eval x)‖) ≤
        1+q*diffLoss q j := by
      let f (h : k) := ‖charAverage χ (fun x => P.eval (x+h)-P.eval x)‖
      have h₀ : f 0 ≤ 1 := charAverage_bound _ _
      have hsum : (∑ h ∈ (univ : Finset k).erase 0, f h) ≤ q*diffLoss q j := by
        calc
          _ ≤ ∑ _ ∈ (univ : Finset k).erase 0, diffLoss q j := by
            apply Finset.sum_le_sum
            intro h hh
            exact hd h (ne_of_mem_erase hh)
          _ ≤ _ := by
            rw [Finset.sum_const,nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (diffLoss_nonneg _ _)
            change ((univ.erase (0:k)).card : ℝ) ≤ (Fintype.card k : ℝ)
            exact_mod_cast ((Finset.card_erase_le (s := (univ : Finset k)) (a := 0)).trans_eq card_univ)
      change ∑ h, f h ≤ _
      rw [← Finset.sum_erase_add (a := (0:k)) (s := (univ : Finset k)) f (Finset.mem_univ _)]
      linarith only [h₀,hsum]
    have hs := (shift_square χ P.eval).trans ((div_le_div_of_nonneg_right hterm hq.le))
    change ‖charAverage χ P.eval‖^2 ≤ (1+q*diffLoss q j)/q at hs
    have he : (1+q*diffLoss q j)/q = q⁻¹+diffLoss q j := by field_simp [hq.ne']
    rw [he] at hs
    exact Real.le_sqrt_of_sq_le hs


open MvPolynomial in
/-- The elementary nonlinear correlation estimate in any finite
coordinate dimension. Instead of choosing coset representatives, average
along the same direction from every base point; all translates have
exactly the same total character sum. -/
theorem multiv_polynomial_sum_le {n j : ℕ} (hn : 0 < n)
    (χ : AddChar k ℂ) (hχ : χ≠0) (P : MvPolynomial (Fin n) k)
    (hP : P.totalDegree=j+1) (hq : j+1 < Fintype.card k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ j+1 → (i:k) ≠ 0) :
    ‖∑ x : Fin n → k, χ (MvPolynomial.eval x P)‖ ≤
      (Fintype.card (Fin n → k) : ℝ)*diffLoss (Fintype.card k : ℝ) j := by
  classical
  let T := homogeneousComponent (j+1) P
  have hp0 : 0 < P.totalDegree := by omega
  have hT : T ≠ 0 := by
    simpa only [hP] using SquareMovement.top_nonzero P hp0
  have hTd : T.totalDegree < Fintype.card k :=
    (homogeneousComponent_isHomogeneous (j+1) P).totalDegree_le.trans_lt hq
  obtain ⟨v,hv⟩ : ∃ v : Fin n → k, MvPolynomial.eval v T ≠ 0 := by
    by_contra! he
    exact hT (SquareMovement.zero_of_all_evaluations hn T hTd he)
  let f (b : Fin n → k) (z : k) := MvPolynomial.eval (fun i => b i + v i*z) P
  have hline (b) : ‖charAverage χ (f b)‖ ≤ diffLoss (Fintype.card k : ℝ) j := by
    let L := SquareMovement.lineSubst P v b
    have hdata := SquareMovement.line_degree_and_top P v b (j+1) hP.le
    have hd : L.natDegree = j+1 := by
      exact le_antisymm hdata.1 (le_natDegree_of_ne_zero (hdata.2 ▸ hv))
    have he : L.eval = f b := funext (SquareMovement.line_eval P v b)
    rw [← he]
    exact polynomial_average_le χ hχ j L hd hchar
  let S : ℂ := ∑ x : Fin n → k, χ (MvPolynomial.eval x P)
  let Q : ℂ := Fintype.card k
  have hQ : Q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hTranslation (z : k) : (∑ b : Fin n → k, χ (f b z)) = S := by
    exact Equiv.sum_comp (Equiv.addRight (fun i : Fin n => v i*z))
      (fun x => χ (MvPolynomial.eval x P))
  have hEq : (∑ b : Fin n → k, charAverage χ (f b)) = S := by
    unfold charAverage
    rw [← Finset.sum_div,Finset.sum_comm]
    simp only [hTranslation,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change Q*S/Q=S
    rw [mul_comm, mul_div_cancel_right₀ _ hQ]
  change ‖S‖ ≤ _
  rw [← hEq]
  calc
    _ ≤ ∑ b : Fin n → k, ‖charAverage χ (f b)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → k, diffLoss (Fintype.card k : ℝ) j := Finset.sum_le_sum (fun b _ => hline b)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]


/-- A simple closed elementary bound, sufficient for exponential
decay in the extension degree at every fixed polynomial degree. -/
theorem diffLoss_le_rpow {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    diffLoss q j ≤ 2*(q⁻¹)^((1:ℝ)/(2:ℝ)^j) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hqInv : 0 < q⁻¹ := inv_pos.mpr hq0
  induction j with
  | zero =>
    simp only [diffLoss,pow_zero,div_one,Real.rpow_one]
    positivity
  | succ j ih =>
    let p : ℝ := q⁻¹
    let A : ℝ := p^((1:ℝ)/(2:ℝ)^j)
    have hA0 : 0 ≤ A := Real.rpow_nonneg hqInv.le _
    have hA : p ≤ A := by
      have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      rw [← Real.rpow_one p]
      exact Real.rpow_le_rpow_of_exponent_ge hqInv (inv_le_one_of_one_le₀ hq)
        ((div_le_one (by positivity)).2 hpow)
    have hs : diffLoss q (j+1) ≤ 2*Real.sqrt A := by
      rw [diffLoss]
      calc
        _ ≤ Real.sqrt (4*A) := Real.sqrt_le_sqrt (by change p + _ ≤ _; linarith)
        _ = _ := by rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt (4:ℝ)=2 from by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    refine hs.trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hqInv.le]
    congr 2
    rw [pow_succ]
    ring

end SemifieldMarkers.FiniteDifferences
