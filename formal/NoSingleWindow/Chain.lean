import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
The code for row i is 2 qᵢ + aᵢ, where q is the reflected second
digit. In every visible fibre there is a unique representative with
the smallest initial state. The other codes form a smaller box.
-/
namespace NoSingleWindow
open Finset

abbrev Chain (d n : ℕ) := Fin (d+1) × (Fin n → Fin (2*d+1))
abbrev Inner (d n : ℕ) := Fin d × (Fin n → Fin (2*d-1))

namespace Chain
variable {d n : ℕ}

/-- Twice the displacement from the initial state, together with the bit. -/
def view (x : Chain d n) (i : Fin n) : ℤ :=
  ((x.2 i).val : ℤ) - 2 * x.1.val

def raise (u : Inner d n) : Chain d n :=
  (⟨u.1.val+1, by omega⟩,
   fun i => ⟨(u.2 i).val+2, by have := (u.2 i).isLt; omega⟩)

def keep (u : Inner d n) : Chain d n :=
  (⟨u.1.val, by omega⟩,
   fun i => ⟨(u.2 i).val, by have := (u.2 i).isLt; omega⟩)

theorem raise_injective : Function.Injective (raise (n := n) (d := d)) := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    simpa [raise] using congrArg (fun p : Chain d n => p.1.val) h
  · funext i
    apply Fin.ext
    simpa [raise] using congrArg (fun p : Chain d n => (p.2 i).val) h

theorem view_raise (u : Inner d n) : view (raise u) = view (keep u) := by
  funext i
  simp only [view, raise, keep]
  omega

def canonical (d n : ℕ) : Finset (Chain d n) :=
  univ \ univ.image raise

theorem bigger_is_raised {x y : Chain d n} (h : view x = view y)
    (lt : y.1.val < x.1.val) : x ∈ univ.image raise := by
  have hi (i : Fin n) : 2 ≤ (x.2 i).val := by
    have e := congrFun h i
    unfold view at e
    omega
  let u : Inner d n :=
    (⟨x.1.val-1, by omega⟩,
     fun i => ⟨(x.2 i).val-2, by have := hi i; have := (x.2 i).isLt; omega⟩)
  refine mem_image.mpr ⟨u, mem_univ _, ?_⟩
  apply Prod.ext
  · apply Fin.ext
    simp only [raise, u]
    omega
  · funext i
    apply Fin.ext
    simp only [raise, u]
    have := hi i
    omega

theorem view_injective_on : Set.InjOn view (↑(canonical d n) : Set (Chain d n)) := by
  intro x hx y hy h
  have nx := (mem_sdiff.mp hx).2
  have ny := (mem_sdiff.mp hy).2
  have same : x.1.val = y.1.val := by
    exact le_antisymm (le_of_not_gt (fun lt => nx (bigger_is_raised h lt)))
      (le_of_not_gt (fun lt => ny (bigger_is_raised h.symm lt)))
  refine Prod.ext (Fin.ext same) ?_
  funext i
  apply Fin.ext
  have e := congrFun h i
  unfold view at e
  omega

theorem view_image :
    (univ : Finset (Chain d n)).image view = (canonical d n).image view := by
  apply Subset.antisymm _ (image_subset_image (subset_univ _))
  rw [image_subset_iff]
  intro x _
  let s := univ.filter (fun y : Chain d n => view y = view x)
  have hs : s.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨y, hy, least⟩ := exists_min_image s (fun z => z.1.val) hs
  have he := (mem_filter.mp hy).2
  refine mem_image.mpr ⟨y, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, he⟩
  intro h
  obtain ⟨u, _, rfl⟩ := mem_image.mp h
  have hmem : keep u ∈ s :=
    mem_filter.mpr ⟨mem_univ _, (view_raise u).symm.trans he⟩
  have bad := least (keep u) hmem
  simp only [raise, keep] at bad
  omega

theorem card_view (d n : ℕ) :
    ((univ : Finset (Chain d n)).image view).card =
      (d+1) * (2*d+1)^n - d * (2*d-1)^n := by
  rw [view_image, card_image_iff.mpr view_injective_on]
  unfold canonical
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ raise_injective]
  simp [Chain, Inner, Fintype.card_prod]

end Chain
end NoSingleWindow
