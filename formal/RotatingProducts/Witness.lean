import RotatingProducts.Coordinates

/-! Exterior witnesses in diagonal coordinates. The scale at the k-th
cut includes the axes with indices 0 through k, so the exterior degree
is k+1. Only elementary coordinate consequences of alternation enter. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {s : Fin n → ℝ} {C : ℝ}

/-- Any choice of k distinct indices gives a product no larger than
the product on the initial segment of length k. -/
theorem leading_product (pos : ∀ i, 0 < s i) (anti : Antitone s)
    (k : Fin n) {I : Row n k.val} (inj : Function.Injective I) :
    (∏ t, s (I t)) ≤ ∏ i ∈ Iio k, s i := by
  let T := univ.image I
  let L := Iio k
  let common := T ∩ L
  have hT : common ⊆ T := inter_subset_left
  have hL : common ⊆ L := inter_subset_right
  have count : T.card = L.card := by
    simp [T, L, card_image_of_injective _ inj, Fin.card_Iio]
  have outside : (T \ common).card = (L \ common).card := by
    rw [card_sdiff_of_subset hT, card_sdiff_of_subset hL, count]
  have diff : (∏ t ∈ T \ common, s t) ≤ ∏ t ∈ L \ common, s t := by
    calc
      _ ≤ ∏ _t ∈ T \ common, s k := by
        refine prod_le_prod (fun t _ => (pos t).le) ?_
        intro t ht
        obtain ⟨htT, htC⟩ := mem_sdiff.mp ht
        apply anti
        exact le_of_not_gt fun h => htC (mem_inter.mpr ⟨htT, mem_Iio.mpr h⟩)
      _ = ∏ _t ∈ L \ common, s k := by rw [prod_const, prod_const, outside]
      _ ≤ _ := by
        refine prod_le_prod (fun _ _ => (pos k).le) ?_
        intro t ht
        exact anti (mem_Iio.mp (mem_sdiff.mp ht).1).le
  rw [← prod_image inj.injOn]
  change (∏ t ∈ T, s t) ≤ ∏ t ∈ L, s t
  rw [← prod_sdiff hT, ← prod_sdiff hL]
  exact mul_le_mul_of_nonneg_right diff (prod_nonneg fun i _ => (pos i).le)

/-- The coordinate estimate after applying the inverse diagonal map
to the exterior vector. The final k slots may be in any order. -/
structure ScaledBound (s : Fin n → ℝ) (C : ℝ) (k : Fin n)
    (w : ArrayOf 𝕜 n k.val) : Prop where
  distinct : ∀ i I, w i I ≠ 0 → Function.Injective I
  bound : ∀ i I, ‖w i I‖ * (s k * ∏ j ∈ Iio k, s j)
    ≤ C * (s i * ∏ t, s (I t))

theorem ScaledBound.row {k : Fin n} {w : ArrayOf 𝕜 n k.val}
    (hw : ScaledBound s C k w) (pos : ∀ i, 0 < s i) (anti : Antitone s)
    (hc : 0 ≤ C) (i : Fin n) (I : Row n k.val) :
    ‖w i I‖ * s k ≤ C * s i := by
  by_cases hz : w i I = 0
  · rw [hz, norm_zero, zero_mul]
    exact mul_nonneg hc (pos i).le
  apply le_of_mul_le_mul_right _ (prod_pos (s := Iio k) fun t _ => pos t)
  rw [mul_assoc, mul_assoc C]
  exact (hw.bound i I).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (leading_product pos anti k (hw.distinct i I hz)) (pos i).le) hc)

/-- The coordinate version of a common normalized exterior output.
No Grassmannian or decomposability condition is imposed. -/
structure Witness (s : Fin n → ℝ) (C : ℝ) (R : Fin n → Fin n → 𝕜)
    (k : Fin n) (w : ArrayOf 𝕜 n k.val) : Prop where
  original : ScaledBound s C k w
  changed : ScaledBound s C k (transform R w)
  noRepeat : ∀ i I, w i I ≠ 0 → ∀ t, I t ≠ i
  move : ∀ i I t, ∃ J, ‖w (I t) J‖ = ‖w i I‖
  large : ∃ i I, 1 ≤ ‖w i I‖

/-- A gap at k suppresses every coordinate with an index past k. -/
def Gap (s : Fin n → ℝ) (C : ℝ) (k : Fin n) : Prop :=
  ∀ j, k < j → C * s j < s k

variable {R : Fin n → Fin n → 𝕜} {k : Fin n} {w : ArrayOf 𝕜 n k.val}

theorem Witness.support (hw : Witness s C R k w)
    (pos : ∀ i, 0 < s i) (anti : Antitone s) (hc : 0 ≤ C)
    (gap : Gap s C k) {i : Fin n} {I : Row n k.val} (hi : 1 ≤ ‖w i I‖) :
    insert i (univ.image I) = Iic k := by
  have small {a : Fin n} {J : Row n k.val} (h : 1 ≤ ‖w a J‖) : a ≤ k := by
    by_contra! hk
    apply (gap a hk).not_ge
    calc
      s k ≤ ‖w a J‖ * s k := le_mul_of_one_le_left (pos k).le h
      _ ≤ C * s a := hw.original.row pos anti hc _ _
  have hn : w i I ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hi
    exact zero_lt_one.not_ge hi
  have hnmem : i ∉ univ.image I := by
    intro hi'
    obtain ⟨t, _, ht⟩ := mem_image.mp hi'
    exact hw.noRepeat i I hn t ht
  apply eq_of_subset_of_card_le
  · intro j hj
    rw [mem_Iic]
    rcases mem_insert.mp hj with rfl | h
    · exact small hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    obtain ⟨J, hJ⟩ := hw.move i I t
    exact small (J := J) (hJ.symm ▸ hi)
  · rw [Fin.card_Iic, card_insert_of_notMem hnmem,
        card_image_of_injective _ (hw.original.distinct i I hn)]
    simp

/-- For each leading column we can contract the witness so that this
column has a large coefficient and all other leading columns disappear. -/
theorem Witness.isolate (hw : Witness s C R k w)
    (pos : ∀ i, 0 < s i) (anti : Antitone s) (hc : 0 ≤ C)
    (gap : Gap s C k) {i : Fin n} (hi : i ≤ k) :
    ∃ I, 1 ≤ ‖w i I‖ ∧ ∀ a, a ≤ k → a ≠ i → w a I = 0 := by
  obtain ⟨u, U, hu⟩ := hw.large
  have hmem : i ∈ insert u (univ.image U) := by
    rw [hw.support pos anti hc gap hu]
    exact mem_Iic.mpr hi
  obtain ⟨I, hI⟩ : ∃ I, 1 ≤ ‖w i I‖ := by
    rcases mem_insert.mp hmem with rfl | h
    · exact ⟨U, hu⟩
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    obtain ⟨I, hi'⟩ := hw.move u U t
    exact ⟨I, hi'.symm ▸ hu⟩
  refine ⟨I, hI, ?_⟩
  intro a ha hai
  have hmem' : a ∈ insert i (univ.image I) := by
    rw [hw.support pos anti hc gap hI]
    exact mem_Iic.mpr ha
  obtain ⟨t, _, ht⟩ := mem_image.mp ((mem_insert.mp hmem').resolve_left hai)
  by_contra hn
  exact hw.noRepeat a I hn t ht

end RotatingProducts
