import ReturnEntropy.Profile

/-! Absorption on all real scales, including the small heights and
the right boundary of a finite rectangle. -/
noncomputable section
namespace ReturnEntropy

open Real

variable {D N σ γ : ℝ} {M : ℝ → ℝ}

def bandRatio (σ γ K V a b c d : ℝ) :=
  (1 + a * (3 : ℝ)^γ + b / K^σ + c * V^γ +
    d * tailFactor γ * V^γ / V) / (2 : ℝ)^σ

theorem band_estimate {S K V a b c d E h : ℝ}
    (hd : 0 ≤ D) (hn : 0 < N) (hsg : σ ≤ γ) (hg : γ < 1)
    (hK : 1 ≤ K) (hV : 1 ≤ V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd' : 0 ≤ d)
    (hS : 0 ≤ S) (hh : K ≤ h)
    (nonneg : ∀ x, 1 ≤ x → 0 ≤ M x)
    (bound : ∀ x, 1 ≤ x → M x ≤ S * profile D N σ γ x)
    (band : M (2*h) ≤ M h + a * M (3*h) + b * M (h/K) + c * M (V*h) +
      d * shells M (V*h) / V + E * profile D N σ γ (2*h)) :
    M (2*h) ≤ (E + bandRatio σ γ K V a b c d * S) * profile D N σ γ (2*h) := by
  have hh' := hK.trans hh
  have h0 : 0 < h := by linarith
  have k0 : 0 < K := by linarith
  have v0 : 0 < V := by linarith
  have x1 : 1 ≤ h/K := (one_le_div k0).mpr hh
  have vh := one_le_mul_of_one_le_of_one_le hV hh'
  have k := (profile_scales hd hn hsg (div_pos h0 k0) hK).1
  rw [mul_div_cancel₀ _ k0.ne'] at k
  have A := (bound (3*h) (by linarith)).trans (mul_le_mul_of_nonneg_left
    (profile_scales hd hn hsg h0 (show 1 ≤ (3:ℝ) by norm_num)).2 hS)
  have B := (bound (h/K) x1).trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (show 0 < K^σ by positivity)).mpr
      (by simpa only [mul_comm (K^σ)] using k :
        profile D N σ γ (h/K) * K^σ ≤ profile D N σ γ h)) hS)
  have cmp := (profile_scales hd hn hsg h0 hV).2
  have C := (bound _ vh).trans (mul_le_mul_of_nonneg_left cmp hS)
  have T := (sum_shells hd hn hsg hg vh hS nonneg bound).trans
    (mul_le_mul_of_nonneg_left cmp (mul_nonneg (tailFactor_pos hg).le hS))
  have T' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left T hd') v0.le
  refine band.trans ?_
  let L := 1 + a * (3 : ℝ)^γ + b / K^σ + c * V^γ +
    d * tailFactor γ * V^γ / V
  have hl : 0 ≤ L := by
    have ht := tailFactor_pos hg
    unfold L
    positivity
  have step := mul_le_mul_of_nonneg_left
    (profile_scales hd hn hsg h0 (show 1 ≤ (2:ℝ) by norm_num)).1
    (show 0 ≤ L / (2:ℝ)^σ * S by positivity)
  have hq : L * S * profile D N σ γ h ≤
      bandRatio σ γ K V a b c d * S * profile D N σ γ (2*h) := by
    convert step using 1
    unfold L
    field_simp
  refine le_trans ?_ (le_of_eq (add_mul E _ _).symm)
  apply le_trans _ (add_le_add_right hq _)
  unfold L
  simp only [div_eq_mul_inv] at B T' ⊢
  linarith only [bound h hh', mul_le_mul_of_nonneg_left A ha,
    mul_le_mul_of_nonneg_left B hb, mul_le_mul_of_nonneg_left C hc, T']

theorem absorb_bands {A L E : ℝ}
    (hd : 0 ≤ D) (hn : 0 < N) (hσ : 0 ≤ σ) (hsg : σ ≤ γ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (lt : L < 1)
    (values : ∀ x, 1 ≤ x → 0 ≤ M x ∧ M x ≤ 1)
    (improve : ∀ S : ℝ, 0 ≤ S → (∀ x, 1 ≤ x → M x ≤ S * profile D N σ γ x) →
      ∀ x, 1 ≤ x → M x ≤ A * profile D N σ γ x ∨
        M x ≤ (E + L*S) * profile D N σ γ x) :
    ∀ x, 1 ≤ x → M x ≤ ((A+E)/(1-L)) * profile D N σ γ x := by
  let Q := (fun x => M x / profile D N σ γ x) '' Set.Ici (1:ℝ)
  let S := sSup Q
  have nb : Q.Nonempty := ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have ht : BddAbove Q := by
    refine ⟨1 / profile D N σ γ 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have up := (profile_scales hd hn hsg (by norm_num : (0:ℝ) < 1) hx).1
    rw [mul_one] at up
    have pos := profile_pos (σ := σ) (γ := γ) hd hn (by norm_num : (0:ℝ) < 1)
    have den := (le_mul_of_one_le_left pos.le (one_le_rpow hx hσ)).trans up
    exact (div_le_div_of_nonneg_right (values x hx).2 (pos.le.trans den)).trans
      (one_div_le_one_div_of_le pos den)
  have main (x : ℝ) (hx : 1 ≤ x) : M x ≤ S * profile D N σ γ x := by
    apply (div_le_iff₀ (profile_pos hd hn (show 0 < x by linarith))).mp
    exact le_csSup ht ⟨x, hx, rfl⟩
  have ps : 0 ≤ S := by
    refine le_trans ?_ (show M 1 / profile D N σ γ 1 ≤ S from le_csSup ht ⟨1,Set.mem_Ici.mpr le_rfl,rfl⟩)
    exact div_nonneg (values 1 le_rfl).1
      (profile_pos hd hn (by norm_num : (0:ℝ) < 1)).le
  have sup : S ≤ A + E + L*S := by
    refine csSup_le nb ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : 1 ≤ x := hx
    have pos := profile_pos (σ := σ) (γ := γ) hd hn (show 0 < x by linarith)
    apply (div_le_iff₀ pos).mpr
    rcases improve S ps main x hx with u | u
    · exact u.trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hL ps]) pos.le)
    · exact u.trans (mul_le_mul_of_nonneg_right (by linarith) pos.le)
  have finish : S ≤ (A+E)/(1-L) :=
    (le_div_iff₀ (by linarith : 0 < 1-L)).mpr (by linarith)
  intro x hx
  exact (main x hx).trans (mul_le_mul_of_nonneg_right finish
    (profile_pos hd hn (show 0 < x by linarith)).le)

end ReturnEntropy
