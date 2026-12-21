import GaussianPins.ExactPins.Matched

/-! For each admissible base the cardinalities occupy a whole interval
of consecutive integers. The chosen scale and grid can be kept fixed. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex Metric MeasureTheory Measure Set
open scoped NNReal ENNReal

variable {m r M : ℕ} {b : ℂ}

def Fits (m r M : ℕ) :=
  4*(H+1)≤m ∧ scale*r≤m ∧ 3*count m H<M ∧ M≤count m H+capacity r

lemma get_plan (h : Fits m r M) (hb : ‖b‖=25*(m:ℝ)) (hl : lattice b) (hr : residue b) :
    ∃ p : Plan, p.b=b ∧ p.N=25*(m:ℝ) ∧ p.size=M := by
  obtain ⟨hw,hs,hlo,hhi⟩ := h
  let p : Plan := ⟨m,r,M-count m H,b,hw,hs,by omega,by omega,hb,hl,hr⟩
  exact ⟨p,rfl,rfl,Nat.add_sub_of_le (show count m H≤M by omega)⟩

theorem prescribe {s : ℝ≥0} (h : Fits m r M) (hb : ‖b‖=25*(m:ℝ))
    (hl : lattice b) (hr : residue b) (hs : 0<s) (he : (25*(m:ℝ))^(s:ℝ)=M) :
    Matched common b M s := by
  obtain ⟨p,hb',hn,hc⟩ := get_plan h hb hl hr
  rw [←hb',←hc]
  exact p.matched hs (by rwa [hn,hc])

lemma size_bounds (h : Fits m r M) : 25*m<M ∧ M<(25*m)^2 := by
  obtain ⟨hw,hs,hl,hu⟩ := h
  rw [count_eq] at hl hu
  have h₁ : 2*H+1≤2*m+1 := by omega
  have h₂ : 2*r+1≤2*m+1 := by unfold scale at hs; omega
  have h₃ : 2*m+1≤3*m := by omega
  have ha := Nat.mul_le_mul h₃ (h₁.trans h₃)
  have hb := Nat.mul_le_mul (h₂.trans h₃) (h₂.trans h₃)
  unfold capacity at hu
  constructor
  · unfold H at hl
    omega
  · exact hu.trans_lt ((Nat.add_le_add (Nat.mul_le_mul_left 4 ha) hb).trans_lt
      (by nlinarith [show 0<m by omega]))

theorem consecutive (h : Fits m r M) (hb : ‖b‖=25*(m:ℝ))
    (hl : lattice b) (hr : residue b) :
    ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=Real.log M/Real.log (25*(m:ℝ)) ∧
      Matched common b M s := by
  obtain ⟨hlo,hhi⟩ := size_bounds h
  have hn : 1<25*(m:ℝ) := by
    have := h.1
    exact_mod_cast (show 1<25*m by omega)
  have hm : 25*(m:ℝ)<M := by exact_mod_cast hlo
  have hm' : (M:ℝ)<(25*(m:ℝ))^2 := by exact_mod_cast hhi
  have hN := zero_lt_one.trans hn
  have hM := hN.trans hm
  have ha := (one_lt_div (Real.log_pos hn)).mpr (Real.log_lt_log hN hm)
  have he : Real.log M/Real.log (25*(m:ℝ))<2 := by
    apply (div_lt_iff₀ (Real.log_pos hn)).mpr
    simpa [Real.log_pow] using Real.log_lt_log hM hm'
  let s : ℝ≥0 := ⟨_,(zero_lt_one.trans ha).le⟩
  refine ⟨s,ha,he,rfl,prescribe h hb hl hr (show 0<s from zero_lt_one.trans ha) ?_⟩
  rw [Real.rpow_def_of_pos hN]
  change Real.exp (Real.log (25*(m:ℝ))*(Real.log M/Real.log (25*(m:ℝ))))=M
  rw [mul_div_cancel₀ _ (Real.log_pos hn).ne',Real.exp_log hM]

end ExactPins
