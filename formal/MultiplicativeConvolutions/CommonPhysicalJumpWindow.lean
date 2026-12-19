import MultiplicativeConvolutions.Exchange

/-! Choose a common narrow window inside [T,3T] from the uniform o(T)
growth estimate. The choice does not know which coupling will be used. -/
noncomputable section
namespace MultiplicativeConvolutions.CommonPhysicalJumpWindow
open scoped Classical
open MultiplicativeConvolutions

theorem choose_common_physical_jump_window
    {X : Type*} (Info : X→ℝ→ℝ)
    (hGrow : ∀ ε>0,∃ T₀>0,∀ T≥T₀,∀ x t₁ t₂,T≤t₁→t₁≤t₂→t₂≤3*T→
      Info x t₂-Info x t₁≤ε*T)
    (b e c : ℝ) (hb : 0<b) (he : 0<e) (hc : 0<c) :
    ∃ T₀>0,∀ T≥T₀,∀ x,∃ t,T≤t-b ∧ t+b≤3*T ∧
      c*(Info x (t+b)-Info x (t-b))≤e := by
  let ε := e/(4*c*b)
  have hε : 0<ε := by unfold ε; positivity
  obtain ⟨U,hU,hGrow'⟩ := hGrow ε hε
  refine ⟨max U (2*b),hU.trans_le (le_max_left _ _),?_⟩
  intro T hT x
  have hB : 2*b≤T := (le_max_right _ _).trans hT
  have hTT : 0<T := (by positivity : 0<2*b).trans_le hB
  let N := ⌊T/b⌋₊
  let O (n : ℕ) := T+(n:ℝ)*(2*b)
  let J (n : ℕ) := Info x (O n)
  have hN₁ : (N:ℝ)≤T/b := Nat.floor_le (div_nonneg hTT.le hb.le)
  have hN₂ : T/(2*b)≤(N:ℝ) := by
    have hN3 : T/b<(N:ℝ)+1 := Nat.lt_floor_add_one (T/b)
    have hh : 2≤T/b := (le_div_iff₀ hb).mpr (by linarith only [hB])
    have hT0 : T/(2*b)=(T/b)/2 := by field_simp
    rw [hT0]
    linarith only [hN3,hh]
  have hEnd : O N≤3*T := by
    unfold O
    have h' := (le_div_iff₀ hb).mp hN₁
    nlinarith only [h']
  have hS : J N-J 0≤ε*T := by
    apply hGrow' T ((le_max_left _ _).trans hT) x (O 0) (O N) ?_ ?_ hEnd
    · simp [O]
    · unfold O
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact le_add_of_nonneg_right (by positivity)
  have hH : c*(J N-J 0)<(N:ℝ)*e := by
    have h₀ : c*(ε*T)=(T/(2*b))*(e/2) := by
      unfold ε
      field_simp; norm_num
    have h₁ := mul_le_mul_of_nonneg_right hN₂ (by positivity : 0≤e/2)
    have hNPos : 0<(N:ℝ) := (div_pos hTT (by positivity)).trans_le hN₂
    have h₂ : (N:ℝ)*(e/2)<(N:ℝ)*e := mul_lt_mul_of_pos_left (by linarith only [he]) hNPos
    exact (mul_le_mul_of_nonneg_left hS hc.le).trans_lt (h₀ ▸ h₁.trans_lt h₂)
  obtain ⟨j,hj,hJ⟩ := common_window (A:=Unit) J (fun j _=>e+c*(J (j+1)-J j))
    N c e hH (fun _ _ _=>le_rfl)
  let t := O j+b
  have hL : t-b=O j := by unfold t; ring
  have hR : t+b=O (j+1) := by unfold t O; push_cast; ring
  refine ⟨t,?_,?_,?_⟩
  · rw [hL]
    exact le_add_of_nonneg_right (by positivity)
  · rw [hR]
    have hN : ((j+1:ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hO : O (j+1)≤O N := by
      unfold O
      have hM := mul_le_mul_of_nonneg_right hN (by positivity : 0≤2*b)
      linarith only [hM]
    exact hO.trans hEnd
  · rw [hL,hR]
    have h := hJ ()
    unfold J at h
    linarith only [h]

end MultiplicativeConvolutions.CommonPhysicalJumpWindow
