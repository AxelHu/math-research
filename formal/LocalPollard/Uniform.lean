import LocalPollard.Pollard

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α b δ z : ℝ} {n : ℕ}

theorem sharpCost_swap (p q a : ℝ) : sharpCost p q a = sharpCost q p a := by
  unfold sharpCost centre trial
  rw [min_comm p q, add_comm p q]

theorem sharpCost_turn (p q a : ℝ) : sharpCost p q a = sharpCost a q p := by
  have h : centre p q a = centre a q p := by
    unfold centre
    rw [show p+q+a=a+q+p by ring]
    apply congrArg (max 0)
    ac_rfl
  unfold sharpCost trial
  rw [h,show p+q+a=a+q+p by ring]

theorem sharpCost_drop {p p' q a : ℝ} (hp : 0 ≤ p') (hpp : p' ≤ p)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    sharpCost p q a ≤ sharpCost p' q a + (p-p') := by
  let u := centre p q a
  obtain ⟨hu,h₁,h₂,h₃⟩ := centre_ok (hp.trans hpp) hq.1 ha.1
  change trial p q a u ≤ _
  have hu' : u ≤ 1 := h₂.trans hq.2
  rcases le_total u p' with h | h
  · apply le_trans _ (add_le_add (trial_optimal hu h h₂ h₃) le_rfl)
    unfold trial
    linarith only [mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hpp)]
  apply le_trans _ (add_le_add (trial_optimal hp le_rfl (h.trans h₂) (h.trans h₃)) le_rfl)
  have h₀ : u ≤ p := h₁
  unfold trial
  linarith only [mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right (show q+a-1 ≤ 1 by linarith [hq.2,ha.2])
      (sub_nonneg.mpr h)]

theorem sharpCost_error {p q a : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (hh : h ∈ Icc (0 : ℝ) 1) :
    sharpCost p q a ≤ sharpCost (max 0 (p-2*h)) q (a*(1-h)) + (2+a)*h := by
  let r := max 0 (p-2*h)
  have hr : 0 ≤ r := le_max_left _ _
  have hr' : r ≤ p := max_le hp.1 (by linarith [hh.1])
  have hg := sharpCost_drop hr hr' hq ha
  have hx := sharpCost_drop (mul_nonneg ha.1 (sub_nonneg.mpr hh.2))
    (mul_le_of_le_one_right ha.1 (sub_le_self 1 hh.1)) hq
    (show r ∈ Icc (0 : ℝ) 1 from ⟨hr,hr'.trans hp.2⟩)
  rw [← sharpCost_turn r q a,← sharpCost_turn r q (a*(1-h))] at hx
  have he : p-2*h ≤ r := le_max_right _ _
  change _ ≤ sharpCost r q _ + _
  linarith only [hg,hx,he]

/-- The sharp limiting cost, with an explicit linear mesh correction. -/
theorem pollard_uniform (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : Tested T h α) :
    sharpCost (mass P) (mass Q) α ≤ triple P Q T + (2+α)*h := by
  have hn : 1 ≤ (n : ℝ) := by
    have hne : n ≠ 0 := by intro h; simp [h] at he
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
  have hh' : h ≤ 1 := by linarith only [he,mul_le_mul_of_nonneg_right hn hh.le]
  exact (sharpCost_error ⟨hp.mass_nn,hp.mass_le⟩ ⟨hq.mass_nn,hq.mass_le⟩
    ⟨ha,ha'⟩ ⟨hh.le,hh'⟩).trans
    (add_le_add (pollard hp hq hr hh he ha ha' ht) le_rfl)

theorem sharpCost_tendsto {p q a : ℕ → ℝ} {P Q A : ℝ}
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q)) (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun n => sharpCost (p n) (q n) (a n)) atTop (𝓝 (sharpCost P Q A)) := by
  have h := ((hp.add hq).add ha).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hu := (tendsto_const_nhds (x := (0 : ℝ))).max
    ((hp.min hq).min (ha.min (h.div_const (2 : ℝ))))
  exact hu.mul (h.sub hu)

theorem pollard_limit {P Q T : ℕ → ℝ → ℝ} {N : ℕ → ℕ} {l a : ℕ → ℝ} {p q c J : ℝ}
    (hp : ∀ j, Band (P j)) (hq : ∀ j, Band (Q j)) (hr : ∀ j, Profile (T j))
    (hl : ∀ j, 0 < l j) (he : ∀ j, (N j : ℝ)*l j = 1)
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (ht : ∀ j, Tested (T j) (l j) (a j))
    (hP : Tendsto (fun j => mass (P j)) atTop (𝓝 p))
    (hQ : Tendsto (fun j => mass (Q j)) atTop (𝓝 q))
    (hA : Tendsto a atTop (𝓝 c)) (hL : Tendsto l atTop (𝓝 0))
    (hJ : Tendsto (fun j => triple (P j) (Q j) (T j)) atTop (𝓝 J)) :
    sharpCost p q c ≤ J := by
  have hc := hJ.add (((tendsto_const_nhds (x := (2 : ℝ))).add hA).mul hL)
  rw [mul_zero,add_zero] at hc
  exact le_of_tendsto_of_tendsto (sharpCost_tendsto hP hQ hA) hc
    (Eventually.of_forall fun j =>
      pollard_uniform (hp j) (hq j) (hr j) (hl j) (he j) (ha j).1 (ha j).2 (ht j))

end LocalPollard
