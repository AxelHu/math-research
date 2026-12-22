import CutOverlaps.HistoryComplexGrouping

/-! A block of positive length preserves the open-family hypotheses.
A common fixed point of the blocks would have to be fixed under
every single letter, by uniqueness for its repeated word. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts (Word)
open TestGeometry (product)

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A} {L n : ℕ}

theorem word_image (family : OpenFamily Δ φ) (ne : w ≠ []) :
    ∃ i, closure (RealMultipliers.word φ w '' Δ) ⊆ closure (φ i '' Δ) := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons i w =>
    refine ⟨i,closure_mono ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,family.maps w hz,rfl⟩

theorem original_word (family : OpenFamily Δ φ) (ne : w ≠ []) :
    Embeds Δ (RealMultipliers.word φ w) ∧
      IsCompact (closure (RealMultipliers.word φ w '' Δ)) := by
  obtain ⟨i,sub⟩ := word_image family ne
  refine ⟨⟨family.maps w,?_,family.hol w,sub.trans (family.letter i).inner⟩,
    (family.compact i).of_isClosed_subset isClosed_closure sub⟩
  clear sub ne
  induction w with
  | nil => exact injOn_id _
  | cons j w ih => exact (family.letter j).inj.comp ih (family.maps w)

theorem fixed_power (family : OpenFamily Δ φ) (i : A) (pos : 0 < L)
    (ho : o ∈ Δ) (fix : (φ i)^[L] o = o) : φ i o = o := by
  have ne : List.replicate L i ≠ [] := fun h => by
    have len := congrArg List.length h
    simp at len
    omega
  obtain ⟨p,_,unique⟩ := (family.fixed_point _ ne).1
  have eq := repeat_word φ i L
  rw [eq] at unique
  have other : (φ i)^[L] (φ i o) = φ i o := by
    rw [← iterate_succ_apply,iterate_succ_apply',fix]
  exact (unique _ ⟨(family.letter i).maps ho,other⟩).trans (unique o ⟨ho,fix⟩).symm

theorem positive_list {u : Word A L} (pos : 0 < L) : List.ofFn u ≠ [] := by
  intro eq
  have len := congrArg List.length eq
  simp at len
  omega

theorem blocked_family [Nonempty A] (family : OpenFamily Δ φ) (pos : 0 < L) :
    OpenFamily Δ (product φ : Word A L → ℂ → ℂ) := by
  have basic (u : Word A L) :
      Embeds Δ (product φ u) ∧ IsCompact (closure (product φ u '' Δ)) := by
    rw [product_word]
    exact original_word family (positive_list pos)
  refine ⟨family.op,family.conn,fun u => (basic u).1,fun u => (basic u).2,?_⟩
  intro x hx
  obtain ⟨i,ne⟩ := family.moves x hx
  obtain ⟨u,eq⟩ := repeat_block φ i L
  refine ⟨u,fun fix => ne (fixed_power family i pos hx ?_)⟩
  rwa [← eq]

end CutOverlaps.History
