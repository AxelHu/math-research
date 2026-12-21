import IrregularPins.SharpProfiles.Definitions

/-! The minimum exists. The left-minimum rule and all interlacing estimates are derived from it. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h q t p c a b : ℝ} {f : ℝ → ℝ}

theorem attained (F : Profile d t f) (p : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    ∃ u ∈ Icc c b, L f p c b = f u-f c+p*(b-u) := by
  let g u := f u-f c+p*(b-u)
  have hg : ContinuousOn g (Icc c b) :=
    ((F.cont.mono (Icc_subset_Icc hc hb)).sub continuousOn_const).add
      ((continuousOn_const.sub continuousOn_id).const_mul p)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcb) hg
  have hs : IsLeast (g '' Icc c b) (g u) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  exact ⟨u,hu,hs.csInf_eq⟩

theorem L_upper (F : Profile d t f) (p : ℝ) (hc : 0 ≤ c) (hb : b ≤ 1)
    {u : ℝ} (hu : u ∈ Icc c b) : L f p c b ≤ f u-f c+p*(b-u) := by
  have hg : ContinuousOn (fun z => f z-f c+p*(b-z)) (Icc c b) :=
    ((F.cont.mono (Icc_subset_Icc hc hb)).sub continuousOn_const).add
      ((continuousOn_const.sub continuousOn_id).const_mul p)
  exact csInf_le (isCompact_Icc.image_of_continuousOn hg).bddBelow ⟨_,hu,rfl⟩

theorem L_lower (F : Profile d t f) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1)
    {z : ℝ} (hz : ∀ u ∈ Icc c b, z ≤ f u-f c+p*(b-u)) : z ≤ L f p c b := by
  obtain ⟨u,hu,he⟩ := attained F p hc hcb hb
  exact (hz u hu).trans_eq he.symm

theorem L_quota (F : Profile d t f) (p : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    L f p c b ≤ p*(b-c) := by
  simpa using L_upper F p hc hb (show c ∈ Icc c b from ⟨le_rfl,hcb⟩)

theorem L_value (F : Profile d t f) (p : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    L f p c b ≤ f b-f c := by
  simpa using L_upper F p hc hb (show b ∈ Icc c b from ⟨hcb,le_rfl⟩)

theorem L_self (F : Profile d t f) (p : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) : L f p c c = 0 := by
  obtain ⟨u,hu,he⟩ := attained F p hc le_rfl hc'
  rw [le_antisymm hu.2 hu.1] at he
  simpa using he

theorem L_debt (F : Profile d t f) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1)
    (hm : ∀ u ∈ Icc c b, debt f q c ≤ debt f q u) : L f q c b = q*(b-c) := by
  refine le_antisymm (L_quota F q hc hcb hb) (L_lower F hc hcb hb ?_)
  intro u hu
  have he := hm u hu
  unfold debt at he
  linarith only [he]

theorem L_mono (F : Profile d t f) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1)
    (hp : q ≤ p) : L f q c b ≤ L f p c b := by
  refine L_lower F hc hcb hb ?_
  intro u hu
  exact (L_upper F q hc hb hu).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hu.2)))

theorem L_increment (F : Profile d t f) (p : ℝ) (hc : 0 ≤ c) (hca : c ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    L f p c b ≤ L f p c a+p*(b-a) := by
  obtain ⟨u,hu,he⟩ := attained F p hc hca (hab.trans hb)
  have h := L_upper F p hc hb (show u ∈ Icc c b from ⟨hu.1,hu.2.trans hab⟩)
  linarith only [h,he]

end SharpProfiles
