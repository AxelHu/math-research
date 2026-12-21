import CutOverlaps.PacketCode

/-! A geometric code on the signed integers. Its mass bound follows
from a finite telescoping sum and needs no infinite series. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

def tariff (B : ℝ) (n : ℕ) := Real.exp (-(n:ℝ)/B)

theorem tariff_step {B : ℝ} (hB : 0 < B) (n : ℕ) :
    tariff B (n+1) ≤ B * (tariff B n - tariff B (n+1)) := by
  have h : Real.exp (1/B)*tariff B (n+1) = tariff B n := by
    rw [tariff,tariff,←Real.exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have l := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/B))
    (show 0 ≤ tariff B (n+1) from (Real.exp_pos _).le)
  rw [h,add_mul,one_mul] at l
  have t := mul_le_mul_of_nonneg_left l hB.le
  rw [mul_add,←mul_assoc,mul_one_div_cancel hB.ne'] at t
  linarith

theorem tariff_sum {B : ℝ} (hB : 0 < B) (n : ℕ) :
    ∑ i ∈ range (n+1), tariff B i ≤ B+1 := by
  rw [sum_range_succ']
  have h : ∑ i ∈ range n, tariff B (i+1) ≤ B*(tariff B 0-tariff B n) := by
    apply (sum_le_sum fun i _ => tariff_step hB i).trans_eq
    rw [←mul_sum]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have eq : tariff B 0 = 1 := by simp [tariff]
  have hp : 0 ≤ tariff B n := (Real.exp_pos _).le
  rw [eq] at h ⊢
  nlinarith

theorem integer_sum {B : ℝ} (hB : 0 < B) (S : Finset ℤ) :
    ∑ z ∈ S, tariff B z.natAbs ≤ 2*(B+1) := by
  let N := S.sup Int.natAbs
  have maps (z : ℤ) (hz : z ∈ S) : z.natAbs ∈ range (N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Int.natAbs) hz))
  rw [←sum_fiberwise_of_maps_to maps]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tariff_sum hB N) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro n _
  have h : S.filter (fun z => z.natAbs = n) ⊆ {(n:ℤ),-(n:ℤ)} := by
    intro z hz
    have hx := (mem_filter.mp hz).2
    simp only [mem_insert,mem_singleton]
    omega
  have hc : (S.filter (fun z => z.natAbs = n)).card ≤ 2 :=
    (card_le_card h).trans ((card_insert_le _ _).trans (by simp))
  calc
    _ = ∑ _ ∈ S.filter (fun z => z.natAbs = n), tariff B n :=
      sum_congr rfl fun _ hz => congrArg (tariff B) (mem_filter.mp hz).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le

def lengthCode (B : ℝ) (z : ℤ) := tariff B z.natAbs / (4*B)

theorem length_positive {B : ℝ} (hB : 0 < B) (z : ℤ) : 0 < lengthCode B z :=
  div_pos (Real.exp_pos _) (by positivity)

theorem length_sum {B : ℝ} (hB : 1 ≤ B) (S : Finset ℤ) :
    ∑ z ∈ S, lengthCode B z ≤ 1 := by
  have hp : 0 < B := by linarith
  simp only [lengthCode,←sum_div]
  exact (div_le_one (by positivity)).mpr ((integer_sum hp S).trans (by linarith))

theorem length_bits {B : ℝ} (hB : 0 < B) (z : ℤ) :
    bits (lengthCode B z) = Real.log B / Real.log 2 + 2 + (|(z:ℝ)|/B) / Real.log 2 := by
  have h₄ : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2*2 from by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [bits,lengthCode,tariff,Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_mul (by norm_num) hB.ne',Real.log_exp,h₄,Nat.cast_natAbs,Int.cast_abs]
  have := log_two_pos
  field_simp
  ring

end CutOverlaps.Dictionary.Packet
