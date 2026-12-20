import WeightedSpectrum.FourImage

/-! The merged masses are precisely the event probabilities of the
same iid stream used in the spatial projection. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open MeasureTheory Finset
open scoped Classical

open Affine (streamLaw prependLetter)

def block (n : ℕ) (z : Address) := List.ofFn (fun i : Fin n => (z i.val).val)

theorem block_succ (n : ℕ) (z : Address) :
    block (n+1) z = (z 0).val :: block n (fun j => z (j+1)) := by
  rw [block, List.ofFn_succ]
  rfl

theorem block_level (n : ℕ) (z : Address) : block n z ∈ level n := by
  simp [block]

theorem block_measurable (n : ℕ) (w : Word) :
    MeasurableSet {z : Address | block n z = w} := by
  induction n generalizing w with
  | zero =>
    by_cases h : [] = w
    · simp [block, ← h]
    · simp [block, h]
  | succ n ih =>
    cases w with
    | nil => simp [block_succ]
    | cons e w =>
      have hm : Measurable (fun z : Address => (z 0).val) :=
        measurable_subtype_coe.comp (measurable_pi_apply 0)
      have ht : Measurable (fun z : Address => fun i => z (i+1)) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)
      simp only [block_succ, List.cons.injEq]
      exact (hm (measurableSet_singleton e)).inter (ht (ih w))

variable (p : Law)

theorem block_mass {n : ℕ} {w : Word} (hw : w ∈ level n) :
    (streamLaw (symbolLaw p)).real {z | block n z = w} = weight p.prob w := by
  induction n generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (level_iff.mp hw)
    simp [he, block]
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      let e : Symbol := ⟨b, mem_alphabet b⟩
      have hs : w ∈ level n := by simpa using hw
      rw [source_decompose (p:=p) (block_measurable _ _), sum_eq_single e]
      · have he : {z : Address | prependLetter (e,z) ∈ {y | block (n+1) y = b :: w}} =
            {z | block n z = w} := by
          ext z
          simp [block_succ, prependLetter, e]
        rw [he, ih hs, weight_cons]
      · intro e' _ hne
        have hval : e'.val ≠ b := fun h => hne (Subtype.ext h)
        simp [block_succ, prependLetter, hval]
      · simp

theorem map_mass (S : System) (n : ℕ) (g : Label) :
    (streamLaw (symbolLaw p)).real {z | S.output (block n z) = g} =
      S.reference p n g := by
  let W := (level n).filter (fun w => S.output w = g)
  let U : ↥W → Set Address := fun w => {z | block n z = w.val}
  have he : {z | S.output (block n z) = g} = ⋃ w, U w := by
    ext z
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨block n z, mem_filter.mpr ⟨block_level n z, h⟩⟩, rfl⟩
    · intro h
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
      exact (congrArg S.output hw).trans (mem_filter.mp w.property).2
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro v w h
    apply Set.disjoint_left.mpr
    intro z hv hw
    exact h (Subtype.ext (Eq.trans (Eq.symm hv) hw))
  have hm : ∀ w, MeasurableSet (U w) := fun w => block_measurable _ w.val
  rw [he, measureReal_iUnion_fintype hd hm, reference, ← sum_attach W]
  refine sum_congr rfl fun w _ => ?_
  exact block_mass p (mem_filter.mp w.property).1

end WeightedSpectrum.Four.System
