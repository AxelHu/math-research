import CutOverlaps.DiscCount
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Embedding

/-! A disk estimate for one difference may use any finite set of
centers. Pad only after the height has been bounded. -/

noncomputable section
open Set
namespace CutOverlaps.Avoid
open Components

variable {Y : Type*} [Zero Y] {q B N : ℕ} {h : ℝ}

theorem pad_centers (S : Finset Y) (count : (S.card:ℝ) ≤ q*h)
    (cap : h ≤ magnitude (B*N)) :
    ∃ c : Fin (q*2^(B*N)) → Y, ∀ y ∈ S, ∃ i, c i = y := by
  have bound : S.card ≤ q*2^(B*N) := by
    have size := count.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))
    unfold magnitude at size
    exact_mod_cast size
  have size : Fintype.card (↥S) ≤ q*2^(B*N) := by simpa using bound
  let e : ↥S ↪ Fin (q*2^(B*N)) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb size)
  refine ⟨Function.extend e Subtype.val (fun _ => 0),fun y hy => ⟨e ⟨y,hy⟩,?_⟩⟩
  exact e.injective.extend_apply _ _ _

end CutOverlaps.Avoid
