import WeightedSpectrum.AffineImage
import WeightedSpectrum.AffineProducts

/-! The merged masses are precisely the event probabilities of the
same iid stream used in the spatial projection. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open MeasureTheory Finset
open scoped Classical

variable (S : System)

def block (n : ℕ) (z : S.Address) := List.ofFn (fun i : Fin n => (z i.val).val)

theorem block_succ (n : ℕ) (z : S.Address) :
    S.block (n+1) z = (z 0).val :: S.block n (fun j => z (j+1)) := by
  rw [block, List.ofFn_succ]
  rfl

theorem block_level (n : ℕ) (z : S.Address) : S.block n z ∈ S.level n := by
  induction n generalizing z with
  | zero => simp [block]
  | succ n ih =>
    obtain ⟨hv, hl⟩ := S.level_iff.mp (ih (fun j => z (j+1)))
    rw [block_succ, level_iff, valid_cons, List.length_cons, hl]
    exact ⟨⟨S.mem_alphabet.mp (z 0).property, hv⟩, rfl⟩

theorem block_measurable (n : ℕ) (w : Word) :
    MeasurableSet {z : S.Address | S.block n z = w} := by
  induction n generalizing w with
  | zero =>
    by_cases h : [] = w
    · simp [block, ← h]
    · simp [block, h]
  | succ n ih =>
    cases w with
    | nil => simp [block_succ]
    | cons e w =>
      have hm : Measurable (fun z : S.Address => (z 0).val) :=
        measurable_subtype_coe.comp (measurable_pi_apply 0)
      have ht : Measurable (fun z : S.Address => fun i => z (i+1)) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)
      simp only [block_succ, List.cons.injEq]
      exact (hm (measurableSet_singleton e)).inter (ht (ih w))

variable {α : ℝ} [IsProbabilityMeasure (S.symbolLaw α)]

theorem block_mass (hα : 0 ≤ α) (hβ : α ≤ 1) {n : ℕ} {w : Word} (hw : w ∈ S.level n) :
    (streamLaw (S.symbolLaw α)).real {z | S.block n z = w} = S.weight α (1-α) w := by
  induction n generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (S.level_iff.mp hw).2
    simp [he, block]
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      obtain ⟨hv, hl⟩ := S.level_iff.mp hw
      obtain ⟨hb, hw'⟩ := (S.valid_cons b w).mp hv
      let e : S.Symbol := ⟨b, S.mem_alphabet.mpr hb⟩
      have hs : w ∈ S.level n := S.level_iff.mpr ⟨hw', Nat.succ.inj hl⟩
      rw [S.source_decompose hα hβ (S.block_measurable _ _), sum_eq_single e]
      · have he : {z : S.Address | prependLetter (e,z) ∈ {y | S.block (n+1) y = b :: w}} =
            {z | S.block n z = w} := by
          ext z
          simp [block_succ, prependLetter, e]
        rw [he, ih hs, weight_cons]
      · intro e' _ hne
        have hval : e'.val ≠ b := fun h => hne (Subtype.ext h)
        simp [block_succ, prependLetter, hval]
      · simp

theorem map_mass (hα : 0 ≤ α) (hβ : α ≤ 1) (n : ℕ) (g : Label) :
    (streamLaw (S.symbolLaw α)).real {z | S.output (S.block n z) = g} =
      S.reference α n g := by
  let W := (S.level n).filter (fun w => S.output w = g)
  let U : ↥W → Set S.Address := fun w => {z | S.block n z = w.val}
  have he : {z | S.output (S.block n z) = g} = ⋃ w, U w := by
    ext z
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨S.block n z, mem_filter.mpr ⟨S.block_level n z, h⟩⟩, rfl⟩
    · intro h
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
      exact (congrArg S.output hw).trans (mem_filter.mp w.property).2
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro v w h
    apply Set.disjoint_left.mpr
    intro z hv hw
    exact h (Subtype.ext (Eq.trans (Eq.symm hv) hw))
  have hm : ∀ w, MeasurableSet (U w) := fun w => S.block_measurable _ w.val
  rw [he, measureReal_iUnion_fintype hd hm, reference, ← sum_attach W]
  refine sum_congr rfl fun w _ => ?_
  exact S.block_mass hα hβ (mem_filter.mp w.property).1

end WeightedSpectrum.Affine.System
