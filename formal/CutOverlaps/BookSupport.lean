import CutOverlaps.BookPrefix

/-! A concrete list for a conditioned translation law.
The index consists of the block position and the spelling
within that single block. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Affine

variable {A E : Type*} [Nonempty A] [AddCommMonoid E]
    (f : A → AddMonoid.End E) (c : A → E) {b t : ℕ}

theorem representation {u w : Word A (t*b)} (same : factors f b t u = factors f b t w) :
    ∃ S : Finset (Fin t × Word A b), point f c (t*b) (extend u) =
      ∑ i ∈ S, vectors f c b t w i := by
  refine ⟨univ.image (select b t u),?_⟩
  have inj : Function.Injective (select b t u) := fun _ _ eq => congrArg Prod.fst eq
  rw [sum_image inj.injOn,expansion]
  exact sum_congr rfl fun i _ => (contribution f c same i).symm

def Supported (b t : ℕ) (w : Word A (t*b)) (p : Law E) :=
  ∀ x, ∃ u : Word A (t*b), factors f b t u = factors f b t w ∧
    p.value x = point f c (t*b) (extend u)

theorem fit {w : Word A (t*b)} {p : Law E} (ok : Supported f c b t w p) :
    Fits (vectors f c b t w) p := by
  intro x
  obtain ⟨u,same,eq⟩ := ok x
  rw [eq]
  exact representation f c same

variable (A) [Fintype A]

omit [Nonempty A] in
theorem size (b t : ℕ) (positive : 0 < b) :
    (Fintype.card (Fin t × Word A b):ℝ) ≤
      (Fintype.card A:ℝ)^b * ((t*b:ℕ):ℝ) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  change ((t*Fintype.card (Fin b → A):ℕ):ℝ) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin]
  push_cast
  rw [mul_comm (t:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast (show 1 ≤ b from positive))) (by positivity)

end CutOverlaps.Dictionary.Affine
