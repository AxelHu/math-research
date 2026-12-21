import CutOverlaps.TotalTiles

/-! The spatial neighbor list, the two charts and all dyadic
scale indices are paid by a fixed polynomial. -/

noncomputable section
namespace CutOverlaps.Angles
open Phase Components Grid

def angularRadius (B : ℕ) := 4*(B:ℝ)^3

def perCell (K : Type*) [Fintype K] (B : ℕ) (t : ℝ) :=
  Fintype.card Bool * boxes K (extent (angularRadius B) t)

def localCost (K : Type*) [Fintype K] (B : ℕ) :=
  ((B:ℝ)+1)*(boxes K B * ((Fintype.card Bool:ℝ)*(2*angularRadius B+3)^Fintype.card K))

def tileCost (K : Type*) [Fintype K] (B : ℕ) := max (globalCost K B) (localCost K B)

def tileDegree (K : Type*) [Fintype K] := Fintype.card K + 1

variable {K : Type*} [Fintype K] {L B : ℕ} {t τ : ℝ}

theorem price_cell (K : Type*) [Fintype K] (B L : ℕ)
    (nn : 0 ≤ t) (slope : Fintype.card K * t ≤ τ) :
    perCell K B (t*L) * tolerance (τ*L) ≤
      (Fintype.card Bool:ℝ)*(2*angularRadius B+3)^Fintype.card K := by
  have bd := box_price K (C := angularRadius B) (t := t*L)
    (by unfold angularRadius; positivity) (by positivity)
  rw [perCell,Nat.cast_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ bd) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left (tolerance_anti ?_) (Nat.cast_nonneg _)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg _)

theorem local_tiles {V : Finset ℕ} (levels : V.card ≤ B*L+1)
    (nn : 0 ≤ t) (slope : Fintype.card K * t ≤ τ) (pos : 0 < L) :
    V.card * (boxes K B * (perCell K B (t*L):ℝ)) * tolerance (τ*L) ≤
      tileCost K B * (L:ℝ)^tileDegree K := by
  have large : (1:ℝ) ≤ L := by exact_mod_cast pos
  have first : (V.card:ℝ) ≤ ((B:ℝ)+1)*L := by
    refine (Nat.cast_le.mpr levels).trans ?_
    push_cast
    linarith only [large]
  have second := price_cell K B L nn slope
  rw [mul_assoc,mul_assoc]
  refine (mul_le_mul first (mul_le_mul_of_nonneg_left second (Nat.cast_nonneg _))
    (by have := tolerance_pos (τ*L); positivity) (by positivity)).trans ?_
  rw [show ((B:ℝ)+1)*L * (boxes K B *
      ((Fintype.card Bool:ℝ)*(2*angularRadius B+3)^Fintype.card K)) = localCost K B * L by
        unfold localCost; ring]
  refine mul_le_mul (le_max_right _ _) ?_ (Nat.cast_nonneg _) ?_
  · exact le_self_pow₀ large (by unfold tileDegree; omega)
  exact le_trans (show 0 ≤ globalCost K B by unfold globalCost; positivity) (le_max_left _ _)

theorem global_tiles {Y : Type*} [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : Y → K → ℝ} (bound : ∀ x i, |f x i| ≤ B*(L:ℝ)) (pos : 0 < L) :
    (grid L f).parts.card * tolerance (Fintype.card K*(L:ℝ)) ≤
      tileCost K B * (L:ℝ)^tileDegree K := by
  refine (total_tiles bound pos).trans ?_
  refine mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ?_ (Nat.le_succ _))
    (by positivity) ?_
  · exact_mod_cast pos
  exact le_trans (show 0 ≤ globalCost K B by unfold globalCost; positivity) (le_max_left _ _)

end CutOverlaps.Angles
