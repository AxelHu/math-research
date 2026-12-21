import CutOverlaps.ProfileCost

/-! A prefix just longer than L divided by the contraction
exponent absorbs fixed perturbations and rounding. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.ProfileArithmetic

variable {s χ a d t ε : ℝ}

theorem choose_loss (pos : 0 < χ) (target : s/χ < t) (d : ℝ) :
    ∃ a ε : ℝ, 0 < a ∧ a < χ ∧ 0 < ε ∧ (s+ε)/a + ε*d < t := by
  let f (u : ℝ) := (s+u)/(χ-u)+u*d
  have h : ContinuousAt f 0 := by
    unfold f
    have h0 : χ - 0 ≠ 0 := by simpa using pos.ne'
    fun_prop (disch := exact h0)
  have ev := (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).eventually
    (gt_mem_nhds (show f 0 < t by simpa [f] using target))
  have small : ∀ᶠ u in 𝓝[>] (0:ℝ), u < χ :=
    (eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,low,bound⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from
    self_mem_nhdsWithin).and (small.and ev)).exists
  exact ⟨χ-ε,ε,sub_pos.mpr low,sub_lt_self _ hε,hε,bound⟩

theorem choose_prefix (pos : 0 < a) (nn : 0 ≤ s) (lt : s/a+ε*d < t)
    (C K : ℝ) (N : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∃ n ≥ N, (L:ℝ)+C ≤ n*a ∧
      s*n+(K+ε*(d*((L:ℝ)+3))) ≤ t*L := by
  let b := s*(N+C/a+1)+(K+ε*(d*3))
  let δ := t-(s/a+ε*d)
  have p : 0 < δ := sub_pos.mpr lt
  have first := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (-C))
  have second := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (b/δ))
  filter_upwards [first,second] with L low high
  let r := ((L:ℝ)+C)/a
  have le : (L:ℝ)+C ≤ ⌈r⌉₊*a := (div_le_iff₀ pos).mp (Nat.le_ceil r)
  refine ⟨N+⌈r⌉₊,Nat.le_add_right _ _,?_,?_⟩
  · exact le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left _ _)) pos.le)
  have up : (⌈r⌉₊:ℝ) ≤ r+1 := (Nat.ceil_lt_add_one
    (div_nonneg (by change -C ≤ (L:ℝ) at low; linarith only [low]) pos.le)).le
  have price : b ≤ L*δ := (div_le_iff₀ p).mp high
  rw [Nat.cast_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl up) nn) le_rfl).trans ?_
  unfold b δ at price
  unfold r
  simp only [div_eq_mul_inv] at price ⊢
  linarith only [price]

end CutOverlaps.ProfileArithmetic
