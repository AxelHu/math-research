import SharpChain.SeparatorOrder

/-! Forcing an actual separator from two heavy outside ranks. -/

noncomputable section
namespace SharpChain

universe u
variable {α : Type u} [Lattice α] {r : α → ℕ} {i : ℕ}
    {w : α → ℝ} {A B S : Finset α}

private theorem force_lower (hr : StrictMono r)
    (hrA : ∀ t ∈ A, r t = i) (hrB : ∀ t ∈ B, r t = i+2)
    (hwA : ∀ t ∈ A, 0 ≤ w t) (hwB : ∀ t ∈ B, 0 ≤ w t)
    (hA : 0 < restWeight w A)
    (hlo : ∀ t ∈ A, chainConflict B w t < 1 - ∑ y ∈ A, w y)
    (hhi : ∀ t ∈ B, chainConflict A w t < 1 - ∑ y ∈ B, w y)
    (hs : 1 < restWeight w A + restWeight w B)
    (h : 3 * (1 - ∑ y ∈ A, w y) < restWeight w B) :
    ∃ z, r z = i+1 ∧ (∀ t ∈ A, t ≤ z) ∧ ∀ t ∈ B, z ≤ t := by
  obtain ⟨a, ha, b, hb, hn, _, _⟩ := twoAt_of_pos hwA hA
  have force (c) (hc : c ∈ A) : r (a ⊔ b) = i+1 ∧ c ≤ a ⊔ b := by
    obtain ⟨x, hx, y, hy, hxy, ⟨hax, hbx, hcx⟩, hay, hby, hcy⟩ :=
      twoAt_triple a b c hwB (by linarith only [hlo _ ha, hlo _ hb, hlo _ hc, h])
    have up {u v} (hu : u ∈ A) (hv : v ∈ B) :=
      lower_before_upper hr (hrA _ hu) (hrB _ hv)
    obtain ⟨hz,he⟩ := middle_forced hr (hrA _ ha) (hrA _ hb) (hrB _ hx) (hrB _ hy)
      hn hxy (up ha hx hax) (up ha hy hay) (up hb hx hbx) (up hb hy hby)
    exact ⟨hz, he.symm ▸ le_inf (up hc hx hcx) (up hc hy hcy)⟩
  have hz := (force a ha).1
  refine ⟨a ⊔ b, hz, fun c hc => (force _ hc).2, ?_⟩
  intro c hc
  have hmiss : chainConflict A w c < restWeight w A := by
    unfold restWeight at hs ⊢
    linarith only [hhi _ hc, hs, peak_nonneg_on hwB]
  have hcomp := lower_comparable hr hrA (fun t ht => (force t ht).2) hz
    (twoAt_conflict c hwA hmiss)
  exact hcomp.resolve_right fun hle => by
    have := hr.monotone hle
    have := hrB c hc
    omega

private theorem force_upper (hr : StrictMono r)
    (hrA : ∀ t ∈ A, r t = i) (hrB : ∀ t ∈ B, r t = i+2)
    (hwA : ∀ t ∈ A, 0 ≤ w t) (hwB : ∀ t ∈ B, 0 ≤ w t)
    (hB : 0 < restWeight w B)
    (hlo : ∀ t ∈ A, chainConflict B w t < 1 - ∑ y ∈ A, w y)
    (hhi : ∀ t ∈ B, chainConflict A w t < 1 - ∑ y ∈ B, w y)
    (hs : 1 < restWeight w A + restWeight w B)
    (h : 3 * (1 - ∑ y ∈ B, w y) < restWeight w A) :
    ∃ z, r z = i+1 ∧ (∀ t ∈ A, t ≤ z) ∧ ∀ t ∈ B, z ≤ t := by
  obtain ⟨a, ha, b, hb, hn, _, _⟩ := twoAt_of_pos hwB hB
  have force (c) (hc : c ∈ B) : r (a ⊓ b) = i+1 ∧ a ⊓ b ≤ c := by
    obtain ⟨x, hx, y, hy, hxy, ⟨hax, hbx, hcx⟩, hay, hby, hcy⟩ :=
      twoAt_triple a b c hwA (by linarith only [hhi _ ha, hhi _ hb, hhi _ hc, h])
    have up {u v} (hu : u ∈ A) (hv : v ∈ B) (h : comparableAt v u) :=
      lower_before_upper hr (hrA _ hu) (hrB _ hv) (Or.symm h)
    obtain ⟨hz,he⟩ := middle_forced hr (hrA _ hx) (hrA _ hy) (hrB _ ha) (hrB _ hb)
      hxy hn (up hx ha hax) (up hx hb hbx) (up hy ha hay) (up hy hb hby)
    rw [← he]
    exact ⟨hz, sup_le (up hx hc hcx) (up hy hc hcy)⟩
  have hz := (force a ha).1
  refine ⟨a ⊓ b, hz, ?_, fun c hc => (force _ hc).2⟩
  intro c hc
  have hmiss : chainConflict B w c < restWeight w B := by
    unfold restWeight at hs ⊢
    linarith only [hlo _ hc, hs, peak_nonneg_on hwA]
  have hcomp := upper_comparable hr hrB (fun t ht => (force t ht).2) hz
    (twoAt_conflict c hwB hmiss)
  exact hcomp.resolve_left fun hle => by
    have := hr.monotone hle
    have := hrA c hc
    omega

/-- A sufficient condition for a genuine cut, with both orientations of
the asymmetric mass hypothesis. No order completion is used. -/
theorem two_rank_separator (hr : StrictMono r)
    (hrA : ∀ t ∈ A, r t = i) (hrB : ∀ t ∈ B, r t = i+2)
    (hwA : ∀ t ∈ A, 0 ≤ w t) (hwB : ∀ t ∈ B, 0 ≤ w t)
    (hA : ∑ y ∈ A, w y < 1) (hB : ∑ y ∈ B, w y < 1)
    (hlo : ∀ t ∈ A, chainConflict B w t < 1 - ∑ y ∈ A, w y)
    (hhi : ∀ t ∈ B, chainConflict A w t < 1 - ∑ y ∈ B, w y)
    (hS : ∀ t ∈ S, chainConflict A w t + chainConflict B w t < 1)
    (hs : 1 < restWeight w A + restWeight w B)
    (h : 3 * (1 - ∑ y ∈ A, w y) < restWeight w B ∨
         3 * (1 - ∑ y ∈ B, w y) < restWeight w A) :
    ∃ z, r z = i+1 ∧ (∀ t ∈ A, t ≤ z) ∧ (∀ t ∈ B, z ≤ t) ∧
      ∀ t ∈ S, z ≤ t ∨ t ≤ z := by
  have gap : ∃ z, r z = i+1 ∧ (∀ t ∈ A, t ≤ z) ∧ ∀ t ∈ B, z ≤ t := by
    rcases h with h|h
    · apply force_lower hr hrA hrB hwA hwB _ hlo hhi hs h
      unfold restWeight at hs ⊢
      linarith only [hB, hs, peak_nonneg_on hwB]
    · apply force_upper hr hrA hrB hwA hwB _ hlo hhi hs h
      unfold restWeight at hs ⊢
      linarith only [hA, hs, peak_nonneg_on hwA]
  obtain ⟨z, hz, hl, hu⟩ := gap
  refine ⟨z, hz, hl, hu, fun t ht => ?_⟩
  by_cases htA : chainConflict A w t < restWeight w A
  · exact lower_comparable hr hrA hl hz (twoAt_conflict t hwA htA)
  have htB : chainConflict B w t < restWeight w B := by
    linarith only [hS _ ht, hs, le_of_not_gt htA]
  exact upper_comparable hr hrB hu hz (twoAt_conflict t hwB htB)

end SharpChain
