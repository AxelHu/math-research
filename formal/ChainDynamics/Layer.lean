import ChainDynamics.Anchor

/-! Each rank cutoff admits a measurable supermodular minorant agreeing
with it on the chosen chain. Interpolation includes the outer gaps. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Dimension

open Finset

private theorem convex_level {a u b : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * a + θ * b = u := by
  rcases (ha.trans hb).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hp := sub_pos.mpr h
    let θ := (u - a) / (b - a)
    have he : θ * (b - a) = u - a := div_mul_cancel₀ _ hp.ne'
    exact ⟨θ, div_nonneg (sub_nonneg.mpr ha) hp.le,
      (div_le_one hp).mpr (by linarith), by linarith⟩

variable {X : Type*} [Lattice X] [MeasurableSpace X] [OrderTop X]
    (D : Dimension X) {s : Finset X} {j : ℕ}

theorem interpolation (op : Operations X) (hd : Measurable D.dim)
    (ho : Ordered (s : Set X)) (hj : j ≤ D.dim ⊤) :
    ∃ H : D.Anchor s j, H.level = j := by
  obtain ⟨A, ha⟩ := D.left_anchor op hd ho j
  obtain ⟨B, hb⟩ := D.right_anchor op hd ho j hj
  obtain ⟨θ, hp, hq, he⟩ := convex_level (a := (A.level : ℝ)) (u := (j : ℝ))
    (b := (B.level : ℝ)) (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb)
  have hm {a b u v : ℝ} (h₁ : a ≤ u) (h₂ : b ≤ v) :
      (1 - θ) * a + θ * b ≤ (1 - θ) * u + θ * v :=
    add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left h₂ hp)
  let H : D.Anchor s j := {
    level := j
    val := fun x => (1 - θ) * A.val x + θ * B.val x
    measurable := (measurable_const.mul A.measurable).add (measurable_const.mul B.measurable)
    super := by
      intro x y
      linarith only [hm (A.super x y) (B.super x y)]
    nonneg := by
      intro x
      simpa only [mul_zero, add_zero] using hm (A.nonneg x) (B.nonneg x)
    lower := by
      intro x
      linarith only [he, hm (A.lower x) (B.lower x)]
    rank := by
      intro x
      linarith only [hm (A.rank x) (B.rank x)]
    height := by
      intro x
      exact (hm (A.height x) (B.height x)).trans_eq he
    small := by
      intro x hx h
      rw [A.small x hx h, B.small x hx h]
      ring
    large := by
      intro x hx h
      rw [A.large x hx h, B.large x hx h]
      exact he }
  exact ⟨H, rfl⟩

def cut (j : ℕ) (x : X) : ℝ := ((min (D.dim x) j : ℕ) : ℝ)

omit [OrderTop X] in
theorem cut_measurable (hd : Measurable D.dim) (j : ℕ) : Measurable (D.cut j) :=
  (measurable_of_countable (fun n : ℕ => ((min n j : ℕ) : ℝ))).comp hd

omit [MeasurableSpace X] [OrderTop X] in
theorem cut_submodular (j : ℕ) : Submodular (D.cut j) := by
  intro x y
  have hm := D.modular x y
  have hx := D.strict.monotone (show x ⊓ y ≤ x from inf_le_left)
  have hy := D.strict.monotone (show x ⊓ y ≤ y from inf_le_right)
  unfold cut
  exact_mod_cast (show min (D.dim (x ⊓ y)) j + min (D.dim (x ⊔ y)) j ≤
    min (D.dim x) j + min (D.dim y) j by omega)

omit [MeasurableSpace X] [OrderTop X] in
theorem cut_strict {z : X × X} (hz : z ∈ crossings X) :
    let k := min (D.dim z.1) (D.dim z.2)
    change (D.cut k) z ≤ -1 := by
  let k := min (D.dim z.1) (D.dim z.2)
  have ha := D.strict (lt_of_le_of_ne (inf_le_left : z.1 ⊓ z.2 ≤ z.1)
    (fun he => hz (Or.inl (inf_eq_left.mp he))))
  have hb := D.strict (lt_of_le_of_ne (inf_le_right : z.1 ⊓ z.2 ≤ z.2)
    (fun he => hz (Or.inr (inf_eq_right.mp he))))
  have h : D.cut k (z.1 ⊓ z.2) + D.cut k (z.1 ⊔ z.2) + 1 ≤ D.cut k z.1 + D.cut k z.2 := by
    unfold cut
    exact_mod_cast (show min (D.dim (z.1 ⊓ z.2)) k + min (D.dim (z.1 ⊔ z.2)) k + 1 ≤
      min (D.dim z.1) k + min (D.dim z.2) k by unfold k; omega)
  change D.cut k (z.1 ⊓ z.2) + D.cut k (z.1 ⊔ z.2) - (D.cut k z.1 + D.cut k z.2) ≤ -1
  linarith

theorem gap_properties (H : D.Anchor s j) (he : H.level = j) (hj : j ≤ D.dim ⊤) (x : X) :
    0 ≤ D.cut j x - H.val x ∧ D.cut j x - H.val x ≤
      ((min j (D.dim ⊤ - j) : ℕ) : ℝ) ∧ (x ∈ s → D.cut j x - H.val x = 0) := by
  have ha := H.height x
  have hb := H.lower x
  have hr := H.rank x
  have hn := H.nonneg x
  rw [he] at ha hb
  unfold rankR at hb hr
  unfold cut
  rw [Nat.cast_min, Nat.cast_min, Nat.cast_sub hj]
  refine ⟨sub_nonneg.mpr (le_min hr ha), le_min ?_ ?_, ?_⟩
  · linarith [min_le_right (D.dim x : ℝ) (j : ℝ)]
  · linarith [min_le_left (D.dim x : ℝ) (j : ℝ)]
  · intro hx
    rcases le_or_gt (D.dim x) j with h | h
    · rw [min_eq_left (Nat.cast_le.mpr h), H.small x hx h]
      exact sub_self _
    · rw [min_eq_right (Nat.cast_le.mpr h.le), H.large x hx h, he, sub_self]

end AnalyticSpectrum.Uncross.Dimension
