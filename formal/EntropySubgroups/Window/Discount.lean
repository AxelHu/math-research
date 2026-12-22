import EntropySubgroups.Window.Strips

/-!
# A telescoping exponential estimate

The growth step charges the ends of a shifted interval. Successive
charges telescope exactly, including the final incomplete pair of strips.
-/

open EntropyIncrements Filter Real
open scoped Topology
noncomputable section

namespace EntropySubgroups.Window

variable {a b d δ L R : ℝ} {f g : Curve}

private theorem stop (hd : 0 ≤ d) (hab : a ≤ b) (hshort : b - a ≤ 2 * d)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers (2 * d) f g) (hn : 0 ≤ δ) :
    δ ≤ exp (-(b - a) / 4 + d / 2 + area (a - d) (b - d) g / 2) *
      remaining δ f a b := by
  have hg (t : ℝ) := (hf t).1.trans (hc.dominates (by positivity) t)
  have hx := area_nonneg (sub_le_sub_right hab d) hg
  have hy := area_nonneg hab (mobility_nonneg hf)
  have hle : δ ≤ remaining δ f a b := by unfold remaining; linarith only [hy]
  exact hle.trans (le_mul_of_one_le_left (hn.trans hle)
    (Real.one_le_exp_iff.mpr (by linarith only [hx, hshort])))

private theorem iterate_strips (hd : 0 < d) (hs : 2 * d ≤ 1)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers (2 * d) f g) (hn : 0 ≤ δ)
    (hbound : ∀ a b, 0 ≤ a → a + d ≤ b - d → b ≤ L →
      2 * d * remaining δ f (a + d) (b - d) ≤ edges f d a b)
    (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (hw : b - a ≤ n * (2 * d)) :
    δ ≤ exp (-(b - a) / 4 + d / 2 + area (a - d) (b - d) g / 2) *
      remaining δ f a b := by
  induction n generalizing a b with
  | zero =>
      rw [Nat.cast_zero, zero_mul] at hw
      exact stop hd.le hab (by linarith only [hw, hd]) hf hc hn
  | succ n ih =>
      rcases le_total (b - a) (2 * d) with hshort | hlong
      · exact stop hd.le hab hshort hf hc hn
      have hmid : a + d ≤ b - d := by linarith only [hlong]
      have hsize : b - d - (a + d) ≤ (n : ℝ) * (2 * d) := by
        rw [Nat.cast_succ] at hw
        linarith only [hw]
      have hstep := remaining_step hd hs hmid hf hc hn (hbound a b ha hmid hb)
      apply (ih (add_nonneg ha hd.le) hmid ((sub_le_self b hd.le).trans hb) hsize).trans
      apply (mul_le_mul_of_nonneg_left hstep (exp_pos _).le).trans_eq
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      have he := edges_split g d (a - d) (b - d)
      rw [sub_add_cancel] at he
      rw [add_sub_cancel_right]
      linarith only [he]

private theorem discount (hd : 0 < d) (hs : 2 * d ≤ 1) (hL : 0 ≤ L)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers (2 * d) f g)
    (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (hbound : ∀ a b, 0 ≤ a → a + d ≤ b - d → b ≤ L →
      2 * d * remaining δ f (a + d) (b - d) ≤ edges f d a b) :
    δ ≤ exp (-L / 4 + d + area 0 L g / 2) := by
  have hg (t : ℝ) := (hf t).1.trans (hc.dominates (by positivity) t)
  rcases le_total L (2 * d) with hsmall | hlarge
  · exact hu.trans (Real.one_le_exp_iff.mpr (by
      linarith only [hsmall, hd, area_nonneg hL hg]))
  have hmid : 0 + d ≤ L - d := by linarith only [hlarge]
  have hstart : remaining δ f d (L - d) ≤ 1 := by
    have h := (hbound 0 L le_rfl hmid le_rfl).trans
      (edges_cap hd.le (fun t => (hf t).2) 0 L)
    rw [zero_add] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (by positivity : 0 < 2 * d)
  obtain ⟨n, hn'⟩ := exists_nat_gt ((L - d - d) / (2 * d))
  have hw := (div_lt_iff₀ (by positivity : 0 < 2 * d)).mp hn'
  have hi := iterate_strips hd hs hf hc hn hbound n hd.le
    (by linarith only [hmid] : d ≤ L - d) (sub_le_self _ hd.le) hw.le
  apply (hi.trans (mul_le_of_le_one_right (exp_pos _).le hstart)).trans
  apply Real.exp_le_exp.mpr
  have he := area_nested hg (show (0:ℝ) ≤ d - d by simp)
    (show L - d - d ≤ L by linarith only [hd])
  linarith only [he]

/-- Short-window discount in terms of the actual upper curve on `[0,L]`. -/
theorem short_window (hd : 0 < d) (hs : 2 * d ≤ 1) (hL : 0 ≤ L) (hR : L ≤ R)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers (2 * d) f g) :
    2 * d * (1 - exp (-area L R f) - exp (-L / 4 + d + area 0 L g / 2)) ≤
      area 0 R g - area 0 R f := by
  let V := area 0 R g - area 0 R f
  let δ := 1 - exp (-area L R f) - V / (2 * d)
  have hV : 0 ≤ V := sub_nonneg.mpr
    (area_mono (hL.trans hR) (fun t _ => hc.dominates (by positivity) t))
  have hu : δ ≤ 1 := by
    unfold δ
    linarith only [exp_pos (-area L R f), div_nonneg hV (by positivity : 0 ≤ 2 * d)]
  have he : 2 * d * δ + (area 0 R g - area 0 R f) = 2 * d * (1 - exp (-area L R f)) := by
    unfold δ V
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : 2 * d ≠ 0), sub_add_cancel]
  have hδ : δ ≤ exp (-L / 4 + d + area 0 L g / 2) := by
    rcases le_total δ 0 with hn | hn
    · exact hn.trans (exp_pos _).le
    exact discount hd hs hL hf hc hn hu
      (fun _ _ ha hab hb => boundary_bound hd.le hs ha hab hb hR hf hc he.le)
  linarith only [he, mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 2 * d)]

end EntropySubgroups.Window
