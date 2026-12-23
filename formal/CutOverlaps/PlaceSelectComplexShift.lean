import CutOverlaps.PlaceSelectComplexPoints

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {a b : ℂ} {X B : Mat}

theorem regular_diag (ha : a ≠ 0) (hb : b ≠ 0) : (diag2 a b).det ≠ 0 := by
  simp [diag2,det_fin_two,ha,hb]

theorem shift (h : a ≠ b) (f : ∀ i j, B i j ≠ 0) (x : X.det ≠ 0) :
    ∃ k ≤ 1, off (B * diag2 a b ^ k * X) := by
  by_cases z : off (B * X)
  · exact ⟨0,Nat.zero_le _,by simpa using z⟩
  refine ⟨1,le_rfl,?_⟩
  rw [pow_one,mul_assoc]
  left
  intro y
  have e : (B * X) 1 0 = 0 := by
    by_contra l
    exact z (.inl l)
  rw [mul_entry] at e
  rw [mul_entry,diag_left,diag_left,if_pos rfl, if_neg one_ne_zero] at y
  have first : X 0 0 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (f 1 0) (sub_ne_zero.mpr h))
    rw [mul_zero]
    linear_combination y - b*e
  rw [first,mul_zero,zero_add] at e
  have second := (mul_eq_zero.mp e).resolve_left (f 1 1)
  exact x (by rw [det_fin_two, first,second, zero_mul,mul_zero,sub_self])

theorem shifted (ha : a ≠ 0) (hb : b ≠ 0) (z : off X) (n : ℕ) :
    off (diag2 a b ^ n * X) := by
  rw [diag_pow]
  unfold off at *
  rw [diag_left,diag_left,if_neg one_ne_zero,if_pos rfl]
  exact z.imp (mul_ne_zero (pow_ne_zero _ hb)) (mul_ne_zero (pow_ne_zero _ ha))

def front (A B : Mat) (k : ℕ) := A^(54-k) * B * A^k
def packet (A B : Mat) (k i j : ℕ) :=
  A^i * B * A^j * B * A^(54-k-(i+j)) * B * A^k

theorem shift_powers {A : Mat} (n : A.det ≠ 0) (B : Mat)
    {k i j : ℕ} (h : i+j ≤ 54-k) :
    (A^j)⁻¹ * (A^i)⁻¹ * front A B k = A^(54-k-(i+j)) * B * A^k := by
  have e := reg_pow n (i+j)
  rw [← Matrix.mul_inv_rev,← pow_add,front,← mul_assoc,← mul_assoc]
  have eq : (A^(i+j))⁻¹ * A^(54-k) = A^(54-k-(i+j)) := by
    have u : A^(54-k) = A^(i+j)*A^(54-k-(i+j)) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [u,adj_assoc e]
  rw [eq]

theorem sample_packet (ha : a ≠ 0) (hb : b ≠ 0) (X B : Mat)
    {k i j : ℕ} (h : i+j ≤ 54-k) :
    sampleAt B (front (diag2 a b) B k * X) (a/b) i j =
      (X * packet (diag2 a b) B k i j).trace := by
  rw [sampleAt,middle,turn_up ha hb,turn_down ha hb]
  let A := diag2 a b
  let V := A^i * B * A^j * B
  calc
    _ = (((A^i)⁻¹ * front A B k) * (X*V*(A^j)⁻¹)).trace := by
      simp only [V,A,mul_assoc]
    _ = ((X*V)*((A^j)⁻¹ * (A^i)⁻¹ * front A B k)).trace := by
      rw [trace_mul_comm]
      simp only [mul_assoc]
    _ = _ := by
      rw [shift_powers (regular_diag ha hb) B h]
      simp only [packet,V,A,mul_assoc]

end Twist

end CutOverlaps.PlaceSelect
