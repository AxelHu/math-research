import TerminalDensity.Cross

/-! Order of the two support sets between successive observations.
The construction uses an extremum in each compact set, including
when infinitely many gaps accumulate at an endpoint. -/

open MeasureTheory Set
namespace TerminalDensity

def EmptyOn (S : Set ℝ) (a b : ℝ) : Prop := ∀ x ∈ Ioo a b, x ∉ S

/-- A block starts in the observation set, has no observations up
to y, and no input in either of its two outer open pieces. -/
structure Block (C E : Set ℝ) (a l y t : ℝ) : Prop where
  start : a ∈ C
  input : l ∈ E
  output : y ∈ C
  finish : t ∈ C
  al : a ≤ l
  ly : l ≤ y
  yt : y ≤ t
  earlier : a < t
  left : EmptyOn E a l
  middle : EmptyOn C a y
  right : EmptyOn E y t

theorem block_or_limit {C E : Set ℝ} (hC : IsCompact C) (hE : IsCompact E)
    (hC0 : 0 ∈ C) (hE0 : 0 ∈ E) {t : ℝ} (ht : t ∈ C) (ht0 : 0 < t) :
    (t ∈ E ∧ ∀ z < t, ∃ u ∈ C, z < u ∧ u < t) ∨
    ∃ a l y, Block C E a l y t := by
  by_cases h : t ∈ E ∧ ∀ z < t, ∃ u ∈ C, z < u ∧ u < t
  · exact Or.inl h
  right
  have hz : ∃ z ∈ Ico 0 t,
      (z ∈ E ∧ EmptyOn E z t) ∨ (t ∈ E ∧ z ∉ C ∧ EmptyOn C z t) := by
    by_cases htE : t ∈ E
    · have hn : ¬∀ z < t, ∃ u ∈ C, z < u ∧ u < t := fun g => h ⟨htE, g⟩
      push Not at hn
      obtain ⟨v, hvt, hv⟩ := hn
      have hv0 : 0 ≤ v := le_of_not_gt (fun hlt => ht0.not_ge (hv 0 hC0 hlt))
      obtain ⟨z, hvz, hzt⟩ := exists_between hvt
      exact ⟨z, ⟨hv0.trans hvz.le, hzt⟩, Or.inr ⟨htE, fun he => hzt.not_ge (hv z he hvz),
        fun x hx he => hx.2.not_ge (hv x he (hvz.trans hx.1))⟩⟩
    · obtain ⟨e, ⟨he, het⟩, hmax⟩ :=
        (hE.inter_right isClosed_Iic).exists_isGreatest ⟨0, hE0, mem_Iic.mpr ht0.le⟩
      have hn : e < t := lt_of_le_of_ne het (fun h => htE (h ▸ he))
      exact ⟨e, ⟨hmax ⟨hE0, ht0.le⟩, hn⟩, Or.inl ⟨he,
        fun x hx hxE => hx.1.not_ge (hmax ⟨hxE, hx.2.le⟩)⟩⟩
  obtain ⟨z, ⟨hz0, hzt⟩, hside⟩ := hz
  obtain ⟨a, ⟨ha, haz⟩, hmax⟩ :=
    (hC.inter_right isClosed_Iic).exists_isGreatest ⟨0, hC0, mem_Iic.mpr hz0⟩
  obtain ⟨y, ⟨hy, hzy⟩, hmin⟩ :=
    (hC.inter_right isClosed_Ici).exists_isLeast ⟨t, ht, mem_Ici.mpr hzt.le⟩
  change a ≤ z at haz
  change z ≤ y at hzy
  have hyt : y ≤ t := hmin ⟨ht, hzt.le⟩
  have hu : (∃ e ∈ E, a ≤ e ∧ e ≤ y) ∧ EmptyOn E y t := by
    rcases hside with ⟨he, hclean⟩ | ⟨htE, hzc, hclean⟩
    · exact ⟨⟨z, he, haz, hzy⟩, fun x hx => hclean x ⟨hzy.trans_lt hx.1, hx.2⟩⟩
    · have hyt' : y = t := hyt.eq_or_lt.resolve_right
        (fun hlt => hclean y ⟨lt_of_le_of_ne hzy (fun heq => hzc (heq ▸ hy)), hlt⟩ hy)
      subst y
      exact ⟨⟨t, htE, haz.trans hzt.le, le_rfl⟩, fun x hx => (lt_asymm hx.1 hx.2).elim⟩
  obtain ⟨⟨e, he, hae, hey⟩, hr⟩ := hu
  obtain ⟨l, ⟨hl, hal⟩, hlmin⟩ :=
    (hE.inter_right isClosed_Ici).exists_isLeast ⟨e, he, mem_Ici.mpr hae⟩
  refine ⟨a, l, y, ha, hl, hy, ht, hal, (hlmin ⟨he, hae⟩).trans hey, hyt,
    haz.trans_lt hzt, ?_, ?_, hr⟩
  · exact fun x hx hxe => hx.2.not_ge (hlmin ⟨hxe, hx.1.le⟩)
  · intro x hx hxc
    rcases le_total x z with hxz | hzx
    · exact hx.1.not_ge (hmax ⟨hxc, hxz⟩)
    · exact hx.2.not_ge (hmin ⟨hxc, hzx⟩)

theorem of_blocks {C E : Set ℝ} (hC : IsCompact C) (hE : IsCompact E)
    (hC0 : 0 ∈ C) (hE0 : 0 ∈ E) {F : ℝ → ℝ}
    (hF : ∀ {a l y t : ℝ}, Block C E a l y t → F a ≤ F t) : Backward F C E := by
  intro t ht ht0
  rcases block_or_limit hC hE hC0 hE0 ht ht0 with he | ⟨a, l, y, h⟩
  · exact Or.inl he
  · exact Or.inr ⟨a, h.start, h.earlier, hF h⟩

end TerminalDensity
