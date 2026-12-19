import MultiplicativeConvolutions.VanishingRefinementCost
import MultiplicativeConvolutions.RefinementParameters

/-! Choose the odd shift family separately for each requested error.
No all-tolerances conclusion for a single fixed denominator is used. -/
namespace MultiplicativeConvolutions.SelectedShiftTelescope
open MultiplicativeConvolutions.RefinementParameters
open MultiplicativeConvolutions.VanishingRefinementCost

theorem selected_shift_telescope (J : ℕ) (S : ℕ→ℕ→ℕ→ℝ) (cover : ℝ→ℕ→ℕ→ℝ)
    (hCover : ∀ d>0,∀ β>0,∃ j₀ : ℕ,∀ j≥j₀,∀ n,cover d n j≤β)
    (hOne : ∀ d n j,cover d n j≤1)
    (hStep : ∀ q : ℕ,Odd q→0<q→∀ d>0,4*d<1/(q:ℝ)→∀ r>0,r<1→∀ n j,
      S q n (j+1)-S q n j≤ -Real.log (1-r)+(cover d n j+(J:ℝ)/q)*((J:ℝ)*Real.log 2-Real.log r))
    (K : ℝ) (hK : 0≤K) :
    ∀ ε>0,∃ q : ℕ,Odd q ∧ 0<q ∧ ∃ N : ℕ,∀ n≥N,∀ L : ℕ,(L:ℝ)≤K*(n:ℝ)→
      S q n L-S q n 0≤ε*(n:ℝ) := by
  intro ε hε
  let η := ε/(2*(K+1))
  have hη : 0<η := div_pos hε (by linarith)
  obtain ⟨r,hr,hr',q,hodd,hq,d,hd,hSmall,β,hβ,hPrice⟩ := exists_refinement_parameters J η hη
  let C := (J:ℝ)*Real.log 2-Real.log r
  let b := -Real.log (1-r)
  let c := (J:ℝ)/(q:ℝ)
  have hC : 0≤C := sub_nonneg.mpr ((Real.log_nonpos hr.le hr'.le).trans
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))))
  have hb : 0≤b := neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hr'.le) (by linarith))
  have hc : 0≤c := by dsimp only [c]; positivity
  let A := b+(1+c)*C
  have hA : 0≤A := add_nonneg hb (mul_nonneg (by linarith) hC)
  obtain ⟨j₀,hj⟩ := hCover d hd β hβ
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(j₀:ℝ)*A/ε)
  refine ⟨q,hodd,hq,N,fun n hn L hL=>?_⟩
  have hM (j : ℕ) := hStep q hodd hq d hd hSmall r hr hr' n j
  have hAll (j : ℕ) : S q n (j+1)-S q n j≤A := (hM j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add (hOne d n j) le_rfl) hC))
  have hTail (j : ℕ) (hj' : j₀≤j) : S q n (j+1)-S q n j≤η := (hM j).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add (hj j hj' n) le_rfl) hC)).trans hPrice)
  have hT := total_increment_bound (S q n) j₀ L A η hA hη.le hAll hTail
  have hN' : 2*(j₀:ℝ)*A≤(n:ℝ)*ε := (div_le_iff₀ hε).mp (hN.trans (by exact_mod_cast hn))
  have hKη : K*η≤ε/2 := by
    dsimp only [η]
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hLη := mul_le_mul_of_nonneg_right hL hη.le
  have hKη' := mul_le_mul_of_nonneg_right hKη (Nat.cast_nonneg n)
  nlinarith only [hT,hLη,hKη',hN']

end MultiplicativeConvolutions.SelectedShiftTelescope
