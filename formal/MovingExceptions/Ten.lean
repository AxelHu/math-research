import MovingExceptions.QuadraticRows
import MovingExceptions.FourCosts

/-! Four-variable quadratics. Three of the four coordinate sets are
covered directly from their affine self-similarity equations. The
fourth coordinate is arbitrary. The result is stated in the full
30-dimensional coefficient space. -/
noncomputable section
namespace MovingExceptions.Fixed.Quadratic
open Module Set MeasureTheory
open scoped ENNReal

theorem contraction (m : ℕ) (hm : 1 < m) :
    ((m : ℝ)^(-(8:ℝ)/5))^5 = ((m : ℝ)^8)⁻¹ := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  rw [show -(8:ℝ)/5 * ↑(5:ℕ) = -↑(8:ℕ) by norm_num]
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]

theorem quadratic_ten {m : Fin 3 → ℕ} (K : Fin 4 → Set ℝ)
    (hm : ∀ i, 1 < m i) (hk : ∀ i : Fin 3, K i.castSucc ⊆ Set.Icc 0 1)
    (b s : ∀ i, Fin (m i) → ℝ)
    (hs : ∀ i j, |s i j| ≤ (m i : ℝ)^(-(8:ℝ)/5))
    (he : ∀ i : Fin 3, K i.castSucc =
      ⋃ j, (fun x => b i j + s i j * x) '' K i.castSucc) :
    dimH (Set.univ : Set (Fin 2 → Coeff)) = 30 ∧
    20 ≤ dimH (exceptional evaluate (Set.pi Set.univ K) 2) := by
  let X := Set.pi Set.univ K
  have hc (i : Fin 3) : LineCover (m i) 5 8 (K i.castSucc) :=
    LineCover.of_affine (hm i) (hk i) (b i) (s i) _
      (by positivity) (contraction (m i) (hm i)).le (hs i) (he i)
  have hp : project '' X ⊆ Set.pi Set.univ (fun i : Fin 3 => K i.castSucc) := by
    rintro _ ⟨x,hx,rfl⟩
    exact fun i _ => hx i.castSucc (Set.mem_univ _)
  have hd : dimH (project '' X) < (↑(2:ℕ) : ℝ≥0∞) := by
    norm_num
    exact (dimH_mono hp).trans_lt (three_lines hc)
  have hh := vector_factor evaluate X last.ker project
    (fun a z => evaluate a.val (liftPoint z)) smooth (fun a x _ => ignore_last a x) hd
  have heq : dimH (Set.univ : Set (Fin 2 → Coeff)) = 30 := by
    rw [Real.dimH_univ_eq_finrank,Module.finrank_pi_fintype]
    norm_num [dimensions.1]
  refine ⟨heq,?_⟩
  rw [heq,dimensions.1,dimensions.2] at hh
  apply (ENNReal.add_le_add_iff_left (show (10:ℝ≥0∞) ≠ ⊤ by norm_num)).mp
  rw [add_comm (10:ℝ≥0∞),add_comm (10:ℝ≥0∞)]
  norm_num at hh ⊢
  exact hh

end MovingExceptions.Fixed.Quadratic
