import CutOverlaps.HistoryPlaneWindow
import CutOverlaps.HistoryComplexBlocks

/-! Points with arbitrarily long exact prefix representations.
An attracting fixed point of a nonempty word has this property,
and it is retained by every word of the original family. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

variable [Nonempty A]

def Address (f : A → ℂ → ℂ) (K : Set ℂ) (o : ℂ) : Prop :=
  ∀ l : ℕ, ∃ u : Word A l, ∃ y ∈ K, product f u y = o

variable (d : Distortion.Data f K)

include d

omit [Nonempty A] in
theorem word_stays (w : List A) : MapsTo (RealMultipliers.word f w) K K := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (d.forward i).comp ih

theorem address_prefix {w : List A} (size : l ≤ w.length) (hx : x ∈ K)
    (eq : RealMultipliers.word f w x = o) : ∃ u : Word A l, ∃ y ∈ K, product f u y = o := by
  obtain ⟨u,e⟩ := one_block (w := w.take l) f (by rw [List.length_take,min_eq_left size])
  refine ⟨u,_,word_stays d (w.drop l) hx,?_⟩
  rw [← List.take_append_drop l w,RealMultipliers.word_append,Function.comp_apply] at eq
  rwa [e]

theorem address_fixed {w : List A} (ne : w ≠ []) (ho : o ∈ K)
    (fix : RealMultipliers.word f w o = o) : Address f K o := by
  intro l
  obtain ⟨u,len,eq⟩ := iterate_word f w l
  have pos := List.length_pos_iff.mpr ne
  exact address_prefix d (w := u) (by rw [len]; exact Nat.le_mul_of_pos_left _ pos)
    ho (by rw [eq,Function.iterate_fixed fix])

theorem Address.word (h : Address f K o) (w : List A) :
    Address f K (RealMultipliers.word f w o) := by
  intro l
  obtain ⟨v,y,hy,eq⟩ := h l
  refine address_prefix d (w := w ++ List.ofFn v) (by simp) hy ?_
  rw [RealMultipliers.word_append,Function.comp_apply,← product_word,eq]

theorem Address.iteration (h : Address f K o) (w : List A) (n : ℕ) :
    Address f K ((RealMultipliers.word f w)^[n] o) := by
  obtain ⟨u,_,eq⟩ := iterate_word f w n
  rw [← eq]
  exact h.word d u

theorem Address.tight (h : Address f K o) (l : ℕ) :
    ∃ u : Word A l, ∀ t ∈ K, dist (product f u t) o ≤ Curve.radius d l := by
  obtain ⟨u,y,hy,eq⟩ := h l
  exact ⟨u,fun _ ht => eq ▸ Curve.cylinder_bound d u ht hy⟩

end CutOverlaps.History.Plane
