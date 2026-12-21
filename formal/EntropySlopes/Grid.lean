import EntropySlopes.PieceUnion
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi

/-!
# Coarse carries for a difference of two fine labels

The carry bound is uniform in the zoom ratio. We prove it here for the
ordinary half-open dyadic partitions of Euclidean space in every dimension.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α G : Type*} [AddCommGroup G]

/-- Given the coarse label of the second point, a difference of fine
labels leaves at most C choices for the coarse label of the first. -/
def Carries (f g : α → G) (C : ℕ) : Prop :=
  ∀ y : G, ∃ R : G → Finset G, (∀ z, (R z).card ≤ C) ∧
    ∀ a b, g b = y → g a ∈ R (f a - f b)

private theorem integer_carry (x y : ℤ) {q : ℤ} (hq : 0 < q) :
    ∃ t : Fin 2, x / q = y / q + (x-y)/q + (t.val : ℤ) := by
  have hl : y / q + (x-y) / q ≤ x / q := by
    apply (Int.le_ediv_iff_mul_le hq).mpr
    rw [add_mul]
    linarith only [Int.ediv_mul_le y hq.ne', Int.ediv_mul_le (x-y) hq.ne']
  have hu : x / q < y / q + (x-y)/q + 2 := by
    apply (Int.ediv_lt_iff_lt_mul hq).mpr
    have h₁ : y < (y/q+1)*q := (Int.ediv_lt_iff_lt_mul hq).mp (by omega)
    have h₂ : x-y < ((x-y)/q+1)*q := (Int.ediv_lt_iff_lt_mul hq).mp (by omega)
    linarith
  by_cases h : x / q = y / q + (x-y)/q
  · exact ⟨0,by simp [h]⟩
  · refine ⟨1,?_⟩
    simp only [Fin.val_one, Nat.cast_one]
    omega

variable {d : ℕ}

def dyad (X : α → Fin d → ℝ) (n : ℕ) (x : α) (i : Fin d) : ℤ :=
  ⌊2^n * X x i⌋

theorem dyad_div (X : α → Fin d → ℝ) {m n : ℕ} (h : m ≤ n)
    (x : α) (i : Fin d) :
    dyad X m x i = dyad X n x i / ↑((2:ℕ)^(n-m)) := by
  unfold dyad
  rw [← Int.floor_div_natCast]
  congr 1
  push_cast
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = 2^m * 2^(n-m) * X x i := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]

theorem dyad_carries (X : α → Fin d → ℝ) {m n : ℕ} (h : m ≤ n) :
    Carries (dyad X n) (dyad X m) (2^d) := by
  intro y
  let q : ℤ := ↑((2:ℕ)^(n-m))
  let v (z : Fin d → ℤ) (b : Fin d → Fin 2) (i : Fin d) :=
    y i + z i / q + ((b i).val : ℤ)
  refine ⟨fun z => univ.image (v z), ?_, ?_⟩
  · intro z
    apply card_image_le.trans
    simp
  intro a b hb
  have hq : 0 < q := by unfold q; positivity
  choose t ht using fun i => integer_carry (dyad X n a i) (dyad X n b i) hq
  refine mem_image.mpr ⟨t,mem_univ _,?_⟩
  funext i
  dsimp [v]
  rw [← hb,dyad_div X h b i,dyad_div X h a i]
  exact (ht i).symm

end EntropySlopes
