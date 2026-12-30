module
public import CommutingLifts.GraphicCutsGrading
public import Mathlib.RingTheory.FiniteType

/-!
# Pinning, comparison with lattice points and strict failure for an unbalanced triangle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift

variable {n : ℕ} {d : Bounds (Labels n)}

def embedding (h : Tight d) :
    {x // Points n d x} ↪ Index n (width d) :=
  (compression n d h).toEmbedding.trans
    (Set.embeddingOfSubset _ _ (show {u | Directed n d u} ⊆ {u | Accepted n (width d) u} from
      fun u e => contained n d h u e _ (fun _ _ => le_rfl)))

theorem le_rank (K : Type*) [CommRing K] [IsDomain K] (h : Tight d) :
    Nat.card {x // Points n d x} ≤ Module.finrank K (space K n (width d)) := by
  rw [rank K (L := width d) (fun i j => by simp [width, add_comm])]
  exact Nat.card_le_card_of_injective _ (embedding h).injective

theorem centered_rank (K : Type*) [CommRing K] [IsDomain K] (h : Tight d)
    {c : Labels n → ℤ} (hc : center d c) :
    Module.finrank K (space K n (width d)) = Nat.card {x // Points n d x} := by
  rw [rank K (L := width d) (fun i j => by simp [width, add_comm]),
      Nat.card_congr (compression n d h)]
  have he : Directed n d = Accepted n (width d) :=
    funext fun u => propext (centered_iff n d h c hc u)
  rw [he]

/-- Relabel the vertices so an ordered triangle with distinct directed
slacks is last. For each m≥2 the translation-bounded space is then
strictly larger in rank than the number of pinned lattice points. -/
theorem strict_rank (K : Type*) [CommRing K] [IsDomain K] (n : ℕ)
    (d : Bounds (Labels (n+2))) (h : Tight d) (hs : Skew n d) (m : ℕ) (hm : 2 ≤ m) :
    Nat.card {x // Points (n+2) (enlarge d m) x} <
      Module.finrank K (space K (n+2) (width (enlarge d m))) := by
  have hd := h.enlarge m
  let e := embedding hd
  obtain ⟨u,hu,hbad⟩ := obstruction n _ hd (scaled n _ hs m hm)
  have hn : ¬ Function.Surjective e := by
    intro he
    obtain ⟨x,hx⟩ := he ⟨u,hu⟩
    have eq : encode (n+2) (enlarge d m) x.val = u := congrArg Subtype.val hx
    have hv := (encode_valid _ _ hd x.val x.property).1
    rw [eq] at hv
    exact hbad hv
  let _ := @Fintype.ofFinite _ (finiteIndex (n+2) (width (enlarge d m)))
  let _ := Fintype.ofInjective e e.injective
  rw [rank K (L := width (enlarge d m)) (fun i j => by simp [width, add_comm]),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective e e.injective hn

end Shift

end GraphicCuts

end
end CommutingLifts
