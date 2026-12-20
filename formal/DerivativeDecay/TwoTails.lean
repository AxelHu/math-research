import DerivativeDecay.Words

/-!
# The two tails

The weight is sampled at the second tail and the matrix at the first.
A common initial string (in the order of the transfer operator) makes
the subsequent weights close in total variation.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Block

variable (T : Block X J E)

/-- The same symbols are prepended to both tails. -/
def coupled : Block (X × X) J E where
  pre j z := (T.pre j z.1, T.pre j z.2)
  p z := T.p z.2
  M z := T.M z.1
  pos z := T.pos z.2
  total z := T.total z.2

theorem words_coupled (n : ℕ) : T.coupled.words n = (T.words n).coupled := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, words, ih]
    rfl

def terminal (D : X → ℝ) (F : X → E) (z : X × X) : E := D z.2 • F z.1

def density (D : X → ℝ) (x : X) (j : J) : ℝ := T.p x j * D (T.pre j x)

theorem coupled_sum (D : X → ℝ) (F : X → E) (n : ℕ) (x y : X) :
    T.coupled.twist^[n] (terminal D F) (x,y) =
      ∑ j, (T.words n).density D y j •
        (T.words n).M x j (F ((T.words n).pre j x)) := by
  rw [← words_twist, words_coupled]
  simp only [twist, coupled, density, terminal, LinearIsometryEquiv.map_smul, mul_smul]

theorem coupled_diagonal (D : X → ℝ) (F : X → E) (n : ℕ) (x : X) :
    T.coupled.twist^[n] (terminal D F) (x,x) =
      T.twist^[n] (fun z => D z • F z) x := by
  rw [← words_twist, words_coupled, ← words_twist]
  rfl

variable {D : X → ℝ} {F : X → E} {u H ε : ℝ} {m n : ℕ}

theorem average_lower (hD : ∀ x, u ≤ D x) (x : X) : u ≤ T.average D x := by
  calc
    u = ∑ j, T.p x j * u := by rw [← Finset.sum_mul, T.total, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD _) (T.pos _ _).le

/-- A bound on the sum of absolute errors of the unnormalized masses
suffices. The exponential error need not involve the frequency. -/
theorem match_tails (hF : ∀ x, ‖F x‖ ≤ 1)
    (hm : ∀ x, ‖T.twist^[m] (fun z => D z • F z) x‖ ≤ H)
    (hd : ∀ x y (v : Fin n → J),
      ∑ j, |(T.words m).density D ((T.words n).pre v y) j -
        (T.words m).density D ((T.words n).pre v x) j| ≤ ε)
    (x y : X) :
    ‖T.coupled.twist^[n + m] (terminal D F) (x,y)‖ ≤ H + ε := by
  rw [Function.iterate_add_apply, ← words_twist, words_coupled, twist]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ v, (T.words n).p y v * (H + ε) := by
      refine Finset.sum_le_sum fun v _ => ?_
      simp only [norm_smul, coupled, Real.norm_of_nonneg ((T.words n).pos y v).le,
        LinearIsometryEquiv.norm_map]
      refine mul_le_mul_of_nonneg_left ?_ ((T.words n).pos _ _).le
      let a := (T.words n).pre v x
      let b := (T.words n).pre v y
      let G := T.coupled.twist^[m] (terminal D F)
      refine (norm_le_norm_sub_add (G (a,b)) (G (a,a))).trans ?_
      rw [add_comm H]
      have ha : ‖G (a,a)‖ ≤ H := by
        unfold G
        rw [coupled_diagonal]
        exact hm a
      refine add_le_add ?_ ha
      unfold G
      rw [coupled_sum, coupled_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hd x y v))
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_right (abs_nonneg _) (hF _)
    _ = _ := by rw [← Finset.sum_mul, total, one_mul]

theorem conditional_bound (hu : 0 < u) (hD : ∀ x, u ≤ D x)
    (hF : ∀ x, ‖F x‖ ≤ 1)
    (hm : ∀ x, ‖T.twist^[m] (fun z => D z • F z) x‖ ≤ H)
    (hd : ∀ x y (v : Fin n → J),
      ∑ j, |(T.words m).density D ((T.words n).pre v y) j -
        (T.words m).density D ((T.words n).pre v x) j| ≤ ε)
    (x y : X) :
    ‖((T.words (n + m)).average D y)⁻¹ •
      T.coupled.twist^[n + m] (terminal D F) (x,y)‖ ≤ (H + ε) / u := by
  have hn := (T.words (n + m)).average_lower hD y
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hu.trans_le hn)).le, inv_mul_eq_div]
  exact div_le_div₀ ((norm_nonneg _).trans (T.match_tails hF hm hd x y))
    (T.match_tails hF hm hd x y) hu hn


end Block

end
end DerivativeDecay
