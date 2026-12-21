import CutOverlaps.DifferenceLocate

/-! A small neighborhood of a witnessing node is still good.
Replacing that node by an entire prefix image is therefore
legitimate even if the image has empty interior. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components Phase

variable {A K : Type*} {g : A → ℂ → ℂ} {I J : Set ℂ}
    {r : RegularSystem g I J} [CompactSpace I] {x y : Path A}
    {B : ℝ} {n : ℕ} {a : I}

theorem Located.near (h : Located r n x y a B) (big : 1 ≤ B)
    (w : I) (close : dist a w ≤ 1/(2*B^2)) :
    gap r n x y ≤ 2*B*‖difference g n x y w‖ := by
  have pb := zero_lt_one.trans_le big
  have nn : 0 ≤ gap r n x y := dist_nonneg
  have size : 2*B^2*dist a w ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp close
  have e : ‖difference g n x y a‖ ≤
      dist (difference g n x y a) (difference g n x y w) + ‖difference g n x y w‖ := by
    rw [dist_eq_norm]
    simpa using norm_add_le (difference g n x y a-difference g n x y w)
      (difference g n x y w)
  have u := mul_le_mul_of_nonneg_left (e.trans (add_le_add (h.variation a w) le_rfl)) pb.le
  linarith only [h.height,u,mul_le_mul_of_nonneg_right size nn]

theorem Located.image (h : Located r n x y a B) (big : 1 ≤ B)
    (H : Action I) (close : ∀ w, dist a (H.map w) ≤ 1/(2*B^2))
    (z : I) {F : ℂ → ℂ} (eq : ∀ w : I, F w = difference g n x y (H.map w)) :
    gap r n x y ≤ 2*B^2*‖F z‖ ∧ Amplitude.Estimates I z F (2*B^2) := by
  have nn := zero_le_one.trans big
  have enough : 2*B ≤ 2*B^2 := by linarith only [mul_le_mul_of_nonneg_right big nn]
  have lower (u : I) : gap r n x y ≤ 2*B*‖F u‖ := by
    rw [eq]
    exact h.near big _ (close u)
  have low (u : I) := (lower u).trans (mul_le_mul_of_nonneg_right enough (norm_nonneg _))
  have upper (u : I) : ‖F u‖ ≤ gap r n x y := by
    rw [eq]
    exact read r n x y (H.map u)
  refine ⟨low z,fun v hv => (upper ⟨v,hv⟩).trans (low z),
    fun v hv => (upper z).trans (low ⟨v,hv⟩),?_⟩
  intro v hv w hw
  rw [←dist_eq_norm]
  let x₁ : I := ⟨w,hw⟩
  let x₂ : I := ⟨v,hv⟩
  change dist (F x₁) (F x₂) ≤ 2*B^2*dist x₁ x₂*‖F z‖
  rw [eq x₁,eq x₂]
  refine (h.variation _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (H.contracts _ _) nn)
    (lower z) (show 0 ≤ gap r n x y from dist_nonneg) (mul_nonneg nn dist_nonneg)).trans_eq ?_
  ring

end CutOverlaps.Interpolate
