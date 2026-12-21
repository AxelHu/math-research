import SemigroupLimits.Arrows

/-!
# Constructing a uniform incidence cover from finitely many ratios
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {I B : Type*} {owner : Fin n → I}
    {R : Finset ℚ} {S : Set ℤ} {entry : B → Fin n → ℤ}

def RowReduced (owner : Fin n → I) (entry : B → Fin n → ℤ) : Prop :=
  ∀ i b s, (∀ j ∈ s, owner j = i) → (∑ j ∈ s, entry b j) = 0 →
    ∀ j ∈ s, entry b j = 0

theorem RowReduced.for_tuple (h : RowReduced owner entry) (v : I → B) (i : I)
    (s : Finset (Fin n)) (hs : ∀ j ∈ s, owner j = i)
    (hz : (∑ j ∈ s, entry (v (owner j)) j) = 0) :
    ∀ j ∈ s, entry (v (owner j)) j = 0 := by
  have he : ∀ j ∈ s, entry (v (owner j)) j = entry (v i) j := by
    intro j hj
    rw [hs j hj]
  rw [sum_congr rfl he] at hz
  intro j hj
  exact (he j hj).trans (h i (v i) s hs hz j hj)

variable [Fintype B]

def alphabet (entry : B → Fin n → ℤ) : Finset ℤ :=
  insert 0 (univ.image (fun u : B × Fin n => entry u.1 u.2))

def letter (entry : B → Fin n → ℤ) (b : B) (k : Fin n) : ↥(alphabet entry) :=
  ⟨entry b k, mem_insert_of_mem (mem_image.mpr ⟨(b,k), mem_univ _, rfl⟩)⟩

def decode (entry : B → Fin n → ℤ) (a : ↥(alphabet entry)) : ℚ := (a.val : ℚ)

theorem decode_injective (entry : B → Fin n → ℤ) : Function.Injective (decode entry) :=
  fun _ _ h => Subtype.ext (Int.cast_injective (α := ℚ) h)

theorem covers_from_ratios (hR : Ratios n S R) (halt : ∀ k, ∃ j, owner k ≠ owner j)
    (he : Separates owner entry) (hx : ∀ b k, entry b k ∈ S)
    (hr : RowReduced owner entry) {L : (I → B) → Prop}
    (hs : ∀ v, L v → ∑ k, entry (v (owner k)) k = 0) :
    Covers (fun t : Arrow owner R => t.pattern entry (decode entry) he
      (decode_injective entry)) L := by
  intro v hv
  let u (k : Fin n) := entry (v (owner k)) k
  have ha := find_arrow hR halt u (fun _ => hx _ _) (hs v hv) (hr.for_tuple v)
  let t : Arrow owner R := ⟨fun k => (ha k).choose, fun k => (ha k).choose_spec.1⟩
  refine ⟨t, fun k => letter entry (v (owner k)) k, ?_⟩
  intro i
  apply t.read_of_fits entry (decode entry) he
  constructor
  · intro k hk
    rw [← hk]
    rfl
  · intro k hk
    rw [← hk]
    exact (ha k).choose_spec.2

end
end SemigroupLimits
