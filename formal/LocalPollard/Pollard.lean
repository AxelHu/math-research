import LocalPollard.Defect

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α b δ z : ℝ} {n : ℕ}

theorem GapAt.iterate (g : GapAt P Q T b δ z)
    (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (ha : 0 < α) (ha' : α ≤ 1) (ht : Tested T h α)
    (hb : b ≤ α*(1-h)) (hδ : 0 < δ) (k : ℕ) :
    (k : ℝ)*(min α (1-α)*δ) ≤ mass P := by
  induction k generalizing P Q z with
  | zero => simpa only [Nat.cast_zero, zero_mul] using hp.mass_nn
  | succ k ih =>
    obtain ⟨U,V,w,hu,hv,hi,hg,hd⟩ := g.step hp hq hr hh he hin ha ha' ht hb hδ
    have hk := ih hg hu hv hi
    rw [Nat.cast_succ]
    linarith only [hk,hd]

/-- Real-interval counterpart of a Pollard bound with a single
sliding-window hypothesis. Here the first input has an interior margin. -/
theorem pollard_inner (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : Tested T h α)
    (hz : 0 ≤ z) (hzp : z ≤ mass P) (hzq : z ≤ mass Q) (hzb : z ≤ α*(1-h)) :
    trial (mass P) (mass Q) (α*(1-h)) z ≤ triple P Q T := by
  rcases ha.eq_or_lt with ha | ha
  · have heq : z = 0 := by rw [← ha] at hzb; linarith
    simpa only [heq,trial,zero_mul] using triple_nn hp hq hr
  rcases ha'.eq_or_lt with hu | hu
  · have hb : α*(1-h) ≤ 1 := by rw [hu]; linarith
    refine (trial_le hz hzp hzq hb).trans ?_
    have hb' := cost_unit hp hq hr hh he ht
    rwa [hu,sub_self,sub_zero] at hb'
  by_contra! hbad
  let δ := trial (mass P) (mass Q) (α*(1-h)) z - triple P Q T
  have hδ : 0 < δ := sub_pos.mpr hbad
  have hg : GapAt P Q T (α*(1-h)) δ z := ⟨hz,hzp,hzq,hzb,by unfold δ; linarith⟩
  have hid := mul_pos (lt_min ha (sub_pos.mpr hu)) hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (mass P / (min α (1-α)*δ))
  exact ((div_lt_iff₀ hid).mp hk).not_ge
    (hg.iterate hp hq hr hh he hin ha ha' ht le_rfl hδ k)

/-- Trim once. Subsequent steps never pay another endpoint loss. -/
theorem pollard_trial (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : Tested T h α)
    (hz : 0 ≤ z) (hzp : z ≤ max 0 (mass P - 2*h)) (hzq : z ≤ mass Q)
    (hzb : z ≤ α*(1-h)) :
    trial (max 0 (mass P - 2*h)) (mass Q) (α*(1-h)) z ≤ triple P Q T := by
  obtain ⟨hi, hin, _⟩ := hp.trim h
  have hm : max 0 (mass P - 2*h) ≤ mass (inside P h) := by
    apply max_le hi.mass_nn
    rcases le_total (2*h) 1 with hu | hu
    · exact inside_mass hp hh hu
    linarith [hp.mass_le,hi.mass_nn]
  exact (trial_mono_left hz hm _ _).trans
    ((pollard_inner hi hq hr hh he hin ha ha' ht hz (hzp.trans hm) hzq hzb).trans
      (trim_cost hp hq hr h))

/-- The maximum is explicit, including the three saturation faces. -/
def centre (p q a : ℝ) := max 0 (min (min p q) (min a ((p+q+a-1)/2)))

def sharpCost (p q a : ℝ) := trial p q a (centre p q a)

theorem centre_ok {p q a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    0 ≤ centre p q a ∧ centre p q a ≤ p ∧ centre p q a ≤ q ∧ centre p q a ≤ a := by
  have hj := min_le_left (min p q) (min a ((p+q+a-1)/2))
  have hk := min_le_right (min p q) (min a ((p+q+a-1)/2))
  exact ⟨le_max_left _ _,max_le hp (hj.trans (min_le_left _ _)),
    max_le hq (hj.trans (min_le_right _ _)),max_le ha (hk.trans (min_le_left _ _))⟩

theorem trial_optimal {p q a : ℝ} (hz : 0 ≤ z) (hp : z ≤ p) (hq : z ≤ q)
    (ha : z ≤ a) : trial p q a z ≤ sharpCost p q a := by
  unfold sharpCost trial centre
  rcases le_total (min (min p q) (min a ((p+q+a-1)/2))) 0 with hl | hl
  · rw [max_eq_left hl,zero_mul]
    rcases le_or_gt z 0 with hz' | hu
    · simp only [le_antisymm hz' hz,zero_mul,le_refl]
    have hh : (p+q+a-1)/2 ≤ 0 := by
      by_contra! h
      exact (lt_min (lt_min (hu.trans_le hp) (hu.trans_le hq))
        (lt_min (hu.trans_le ha) h)).not_ge hl
    exact mul_nonpos_of_nonneg_of_nonpos hz (by linarith)
  rw [max_eq_right hl]
  rcases le_total (min p q) (min a ((p+q+a-1)/2)) with hu | hu
  · rw [min_eq_left hu]
    have h₀ : z ≤ min p q := le_min hp hq
    have h₁ := hu.trans (min_le_right _ _)
    linarith only [mul_nonneg (sub_nonneg.mpr h₀)
      (show 0 ≤ p+q+a-1-min p q-z by linarith only [h₀,h₁])]
  rw [min_eq_right hu]
  rcases le_total a ((p+q+a-1)/2) with h | h
  · rw [min_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ p+q+a-1-a-z by linarith only [ha,h])]
  rw [min_eq_right h]
  linarith only [sq_nonneg (z-(p+q+a-1)/2)]

theorem pollard (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : Tested T h α) :
    sharpCost (max 0 (mass P - 2*h)) (mass Q) (α*(1-h)) ≤ triple P Q T := by
  have hh' : h ≤ 1 := by
    have hn : 1 ≤ (n : ℝ) := by
      have hne : n ≠ 0 := by intro h; simp [h] at he
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
    linarith only [he,mul_le_mul_of_nonneg_right hn hh.le]
  obtain ⟨hz,h₁,h₂,h₃⟩ := centre_ok
    (le_max_left (0 : ℝ) (mass P - 2*h)) hq.mass_nn (mul_nonneg ha (sub_nonneg.mpr hh'))
  exact pollard_trial hp hq hr hh he ha ha' ht hz h₁ h₂ h₃

end LocalPollard
