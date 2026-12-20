import SeparatedIndicators.Minimum

/-!
The two obstacle formulas cover every positive mesh size and cap.
The discrete contact index is constructed by a least-element argument.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle

theorem half_bound (n : ℕ) :
    n^2/4 ≤ (n/2)*(n/2+1) := by
  have hu : n ≤ 2*(n/2)+1 := by omega
  have hh : n^2 ≤ 4*((n/2)*(n/2+1))+1 := by
    nlinarith only [Nat.pow_le_pow_left hu 2]
  omega

theorem contact_exists {n : ℕ} {δ h : ℝ} (hd : 0 < δ) (hh : 0 < h)
    (hc : 2*h < δ*(↑(n^2/4 : ℕ) : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ n ∧
      δ*m*((m:ℝ)-1) < 2*h ∧ 2*h ≤ δ*m*((m:ℝ)+1) ∧
      (2*m = n → 2*h ≤ δ*(m:ℝ)^2) := by
  classical
  have hb : (↑(n^2/4 : ℕ) : ℝ) ≤ ↑(n/2 : ℕ)*(↑(n/2 : ℕ)+1 : ℝ) := by
    exact_mod_cast half_bound n
  have ha : 2*h ≤ δ*↑(n/2 : ℕ)*(↑(n/2 : ℕ)+1 : ℝ) := by
    linarith only [hc,mul_le_mul_of_nonneg_left hb hd.le]
  have he : ∃ m : ℕ, 2*h ≤ δ*m*((m:ℝ)+1) := ⟨n/2,ha⟩
  let m := Nat.find he
  have hu : 2*h ≤ δ*m*((m:ℝ)+1) := Nat.find_spec he
  have hm : 0 < m := by
    by_contra! hm
    rw [show m = 0 by omega] at hu
    norm_num at hu
    linarith only [hh,hu]
  have hl : m ≤ n/2 := Nat.find_min' he ha
  refine ⟨m,hm,by omega,?_,hu,?_⟩
  · have hp : ¬2*h ≤ δ*↑(m-1 : ℕ)*(↑(m-1 : ℕ)+1 : ℝ) :=
      Nat.find_min he (show m-1 < m by omega)
    rw [Nat.cast_sub hm,Nat.cast_one] at hp
    linarith only [lt_of_not_ge hp]
  · intro hj
    have hs : (2*m)^2/4=m^2 := by rw [mul_pow]; omega
    rw [← hj,hs,Nat.cast_pow] at hc
    exact hc.le

theorem complete_minimum (n : ℕ) {δ h : ℝ} (hd : 0 < δ) (hh : 0 < h) :
    (δ*(↑(n^2/4 : ℕ) : ℝ) ≤ 2*h ∧
      exactMinimum n δ h (2*δ*n*h-δ^2*n*((n:ℝ)^2-1)/12)) ∨
    (2*h < δ*(↑(n^2/4 : ℕ) : ℝ) ∧
      ∃ m : ℕ, 0 < m ∧ 2*m ≤ n ∧
        δ*m*((m:ℝ)-1) < 2*h ∧ 2*h ≤ δ*m*((m:ℝ)+1) ∧
        exactMinimum n δ h (2*δ*m*h+2*h^2/m-δ^2*m*((m:ℝ)^2-1)/6)) := by
  rcases le_or_gt (δ*(↑(n^2/4 : ℕ) : ℝ)) (2*h) with hc|hc
  · exact Or.inl ⟨hc,short_minimum hd.le hc⟩
  · obtain ⟨m,hm,hw,hl,hu,hj⟩ := contact_exists hd hh hc
    exact Or.inr ⟨hc,m,hm,hw,hl,hu,long_minimum hd.le hm hw hl.le hu hj⟩

end SeparatedIndicators.Obstacle
