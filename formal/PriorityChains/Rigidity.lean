import PriorityChains.Exact
import PriorityChains.Disjoint

/-! Root equality is equivalent to a tree of mass identities with one common budget. -/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

theorem gap_scalar {a b d s D : ℝ} (hd : 0 < d) (hle : d ≤ D)
    (hg : b+s^2*D-2*s*a = 0) (hu : a^2/d ≤ b) : a^2/d = b := by
  apply le_antisymm hu
  rw [le_div_iff₀ hd]
  have he : b+s^2*d-2*s*a ≤ 0 := by
    linarith only [hg,mul_le_mul_of_nonneg_left hle (sq_nonneg s)]
  linarith only [sq_nonneg (a-s*d),mul_nonpos_of_nonpos_of_nonneg he hd.le]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
variable {h w : ι → ℝ}

theorem card_le_bound [Nonempty ι] (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i) :
    (Fintype.card ι : ℝ) ≤ bound h w (Fintype.card ι) univ kernel := by
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨μ,hp,hd,he⟩ := baseline hh
  rw [← he]
  exact measurable_bound hh hw (fun i => measurableSet_singleton i) hd

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : ι → Set Ω}

omit [DecidableEq ι] [IsFiniteMeasure μ] in
theorem root_le {D : ℝ} (ha : charges μ T h univ D) :
    sSup (costs μ 2 h T) ≤ D := by
  have ht : (costs μ 2 h T).Nonempty :=
    ⟨_,fun _ => ∅,fun _ => MeasurableSet.empty,fun _ => Set.empty_subset _,
      fun _ _ _ => Set.disjoint_left.mpr (fun _ he _ => he),rfl⟩
  apply csSup_le ht
  rintro _ ⟨E,hE,hs,hp,rfl⟩
  have hh := ha E hE (fun i ω hω => ⟨(mem_active i ω).mpr (hs i hω),subset_univ _⟩) hp
  norm_num [spend,Real.rpow_two]
  exact hh

theorem ratio_eq_iff [Nonempty ι] (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i)
    (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (costs μ 2 h T)) :
    (numeratorRoot μ T h)^2 / sSup (costs μ 2 h T) =
      bound h w (Fintype.card ι) univ kernel ↔
    ∃ s D, s ≠ 0 ∧ exactTree μ T h w (Fintype.card ι) univ kernel s D := by
  have hu := measurable_bound hh hw hT hd
  have hb : 0 < bound h w (Fintype.card ι) univ kernel :=
    lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos) (card_le_bound hh hw)
  rw [← card_univ] at hu hb ⊢
  constructor
  · intro he
    have hn : numeratorRoot μ T h ≠ 0 := by
      intro hzero
      rw [← he,hzero] at hb
      simp at hb
    have hs := div_ne_zero hn hd.ne'
    refine ⟨_,_,hs,(exact_iff hh hw hT univ kernel hs _).mpr ⟨root_charges hh,?_⟩⟩
    rw [gap,mass_root,← he]
    field_simp
    ring
  · rintro ⟨s,D,hs,ht⟩
    obtain ⟨ha,hg⟩ := (exact_iff hh hw hT univ kernel hs D).mp ht
    rw [gap,mass_root] at hg
    exact gap_scalar hd (root_le ha) hg hu

end PriorityChains
