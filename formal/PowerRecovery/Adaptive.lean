import PowerRecovery.Protocol
import PowerRecovery.Budget
import PowerRecovery.Separation

/-! The base input precedes all choices made by the protocol.
Only the second input uses its actual list of queries. -/

noncomputable section
namespace PowerRecovery

universe u

variable {n : ℕ} {d : ℝ} {β : Type u} {v : ℕ} {m : Fin (n+1) → ℕ}
  {W : Fin (n+1) → ℝ} {z : ℝ}

theorem indistinguishable {cap : ℝ} (P : Protocol cap β n)
    (hd : 0 ≤ d)
    (hsum : ∀ f, IsMix f → ∑ i, (P.path f i).val ≤ n*d)
    (hpos : ∀ j, 0 ≤ W j)
    (ha : Function.Injective (param ∘ m))
    (hw : ∀ j, (param (m j) + d)^n / nodeProduct (param ∘ m) j ≤ W j)
    (hW : ∑ i, W i ≤ 12) (hz : 0 ≤ z) (hs : ∀ i, 48 * param (m i) ≤ z)
    (hv : 3*z ≤ param v) :
    ∃ f g, IsMix f ∧ IsMix g ∧ P.output f = P.output g ∧
      1/26 ≤ (1+z) * (moment z g - moment z f) := by
  let f := first v m W
  let x (i : Fin n) : ℝ := P.path f i
  let w := coeff (param ∘ m) x (param v)
  have hp (j) : 0 < (param ∘ m) j := param_pos _
  have hx (i) : 0 ≤ x i := (P.path f i).property.1
  have hbudget : ∑ i, x i ≤ n*d := hsum f (first_mix _ _ hpos)
  have hmax (j) : (param ∘ m) j ≤ param v := by
    change param (m j) ≤ _
    linarith only [param_pos (m j), hs j,hv]
  have h (j) : |w j| ≤ W j := by
    refine (coeff_bound hp hmax hx j).trans (le_trans ?_ (hw j))
    exact div_le_div_of_nonneg_right (denominator_mean hx hd hbudget (hp j))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  refine ⟨f,second v m W w, first_mix _ _ hpos,
    second_mix _ _ h (coeff_sum ha hx (param_pos v)), P.same _ _ ?_,
    probe_contrast h hW hz hs hv⟩
  intro i
  apply Eq.symm
  have h0 := move_moment v m W w (hx i)
  have he := coeff_response ha hp hx (param_pos v) i
  change ∑ j, w j * response (param (m j)) (x i) = response (param v) (x i) at he
  rw [he, sub_self, mul_zero] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
    (add_pos_of_pos_of_nonneg zero_lt_one (hx i)).ne')

end PowerRecovery
