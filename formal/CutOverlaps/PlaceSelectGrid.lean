import CutOverlaps.PlaceSelectFrame
import CutOverlaps.PlaceSelectDiag

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {a b : ℂ} {B : Mat}

private theorem avoid (a b : ℂ) (an : a ≠ 0) (e : Function.Injective (fun i : ℕ => (b/a)^i))
    (u v : Fin 4 → ℂ) (h : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    ∃ m : Fin 5, ∀ i, a^m.val * u i + b^m.val * v i ≠ 0 := by
  have unique (i : Fin 4) (m n : Fin 5)
      (hm : a^m.val * u i + b^m.val * v i = 0)
      (hn : a^n.val * u i + b^n.val * v i = 0) : m = n := by
    have aux (k : Fin 5) (hk : a^k.val * u i + b^k.val * v i = 0) :
        (b/a)^k.val * v i = -u i := by
      rw [div_pow]
      field_simp
      linear_combination hk
    have nv : v i ≠ 0 := by
      intro z
      have t := aux m hm
      simp [z] at t
      exact ((h i).resolve_right (not_not.mpr z)) t
    exact Fin.ext (e (mul_right_cancel₀ nv ((aux m hm).trans (aux n hn).symm)))
  by_contra! bad
  choose f hf using bad
  have inj : Function.Injective f := by
    intro m n eq
    exact unique (f m) m n (hf m) (by rw [eq]; exact hf n)
  have card := Fintype.card_le_of_injective f inj
  simp at card

private theorem seen (full : ∀ i j, B i j ≠ 0) {f : Form} (hf : f ≠ 0) :
    ∃ i j : Fin 2, f (single i i 1 * B * single j j 1) ≠ 0 := by
  by_contra! bad
  apply hf
  ext M
  change f M = 0
  rw [matrix_eq_sum_single M, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := bad i j
  rw [cut_entry] at h
  have eq : single i j (M i j) = (M i j / B i j) • single i j (B i j) := by
    rw [smul_single, smul_eq_mul,div_mul_cancel₀ _ (full i j)]
  rw [eq,map_smul,h,smul_zero]

private theorem either {f : Fin 2 → ℂ} {i : Fin 2} (h : f i ≠ 0) :
    f 0 ≠ 0 ∨ f 1 ≠ 0 := by
  fin_cases i
  · exact .inl h
  · exact .inr h

theorem grid (an : a ≠ 0) (e : Function.Injective (fun i : ℕ => (b/a)^i))
    (full : ∀ i j, B i j ≠ 0) (f : Fin 4 → Form) (hf : ∀ i, f i ≠ 0) :
    ∃ m n : Fin 5, ∀ i, f i (diag2 (a^m.val) (b^m.val) * B *
      diag2 (a^n.val) (b^n.val)) ≠ 0 := by
  choose row col hr using fun i => seen full (hf i)
  let g := fun i j => f i (single j j 1 * B * single (col i) (col i) 1)
  obtain ⟨m,hm⟩ := avoid a b an e (fun i => g i 0) (fun i => g i 1)
    (fun i => either (f := g i) (i := row i) (hr i))
  let w := fun i j => f i (diag2 (a^m.val) (b^m.val) * B * single j j 1)
  have good (i) : w i (col i) ≠ 0 := by
    dsimp only [w]
    rw [diag_sum]
    simpa only [add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul] using hm i
  obtain ⟨n,hn⟩ := avoid a b an e (fun i => w i 0) (fun i => w i 1)
    (fun i => either (f := w i) (i := col i) (good i))
  refine ⟨m,n,fun i => ?_⟩
  rw [diag_sum (a^n.val)]
  simpa only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul] using hn i

end CutOverlaps.PlaceSelect
