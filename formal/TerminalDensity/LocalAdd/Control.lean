import TerminalDensity.LocalAdd.Bracket

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {P Q T : ℝ → ℝ} {h η c : ℝ} {n : ℕ}

theorem Tested.unit (ht : Tested T h c) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) : Tested T 1 c := by
  intro u hu hv
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => u+(i : ℝ)*h) (n := n) (f := T) (μ := volume)
    (fun _ _ => hr.ii _ _)
  simp only [Nat.cast_zero, zero_mul, add_zero, he, Nat.cast_succ, add_mul, one_mul,
    ← add_assoc] at hsum
  calc
    _ = ∑ _i ∈ Finset.range n, c*h := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, he]
    _ ≤ ∑ i ∈ Finset.range n, block T (u+i*h) h := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : (i : ℝ)+1 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      exact ht _ (add_nonneg hu (by positivity))
        (by linarith [mul_le_mul_of_nonneg_right hi' hh.le])
    _ = _ := hsum

theorem total_cap (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hη : 0 < η) (hh : 0 < h) (he : (n : ℝ)*h = 1) (hhη : h ≤ η)
    (ht : Tested T h (c-η/2)) (hQ : η^2 ≤ mass Q)
    (hJ : triple P Q T ≤ η^2*h/2) : mass P ≤ 1-c+η := by
  have hcost : triple P Q T ≤ η^3*1/2 := by
    linarith only [hJ, mul_le_mul_of_nonneg_left hhη (sq_nonneg η)]
  have hc := window hp hq hr hη zero_lt_one le_rfl (ht.unit hr hh he) hQ hcost
  exact hp.total hc (n := 1) (by norm_num)

theorem local_cap (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hη : 0 < η) (hh : 0 < h) (he : (n : ℝ)*h = 1) (hhη : h ≤ η) (hη1 : η ≤ 1)
    (ht : Tested T h (c-η/2)) (hQ : η^2 ≤ mass Q)
    (hJ : triple P Q T ≤ η^2*h/2) (hs : 1-c+3*η ≤ mass P + mass Q) :
    Cap P h (1-c+η) := by
  have hb := total_cap hp hq hr hη hh he hhη ht hQ hJ
  have hl : η ≤ mass Q := by linarith
  apply extend_cap hp hh (hhη.trans hη1)
  intro u hu hv
  have hw := test_product hp hq hr ht hh hu hv
  by_contra! ha
  have hd : η*h/2 < block P u h - (1-(c-η/2))*h := by linarith only [ha]
  have hm := mul_lt_mul_of_pos_left hd (hη.trans_le hl)
  have hx := mul_le_mul_of_nonneg_right hl (show 0 ≤ η*h/2 by positivity)
  linarith only [hm,hx,hw,hJ]

theorem good_shift (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hη : 0 < η) (hh : 0 < h) (he : (n : ℝ)*h = 1) (hhη : h ≤ η)
    (hc : 2*η ≤ c) (hc1 : c ≤ 1)
    (ht : Tested T h (c-η/2)) (hP : η^2 ≤ mass P) (hQ : η^2 ≤ mass Q)
    (hJ : triple P Q T ≤ η^2*h/2) (hs : 1-c+3*η ≤ mass P + mass Q) :
    ∃ t : ℝ, |t| ≤ h ∧ η^2 ≤ cross P Q t ∧ cross P Q t ≤ mass P - 2*η^2 := by
  have hη1 : η ≤ 1 := by linarith
  have capP := local_cap hp hq hr hη hh he hhη hη1 ht hQ hJ hs
  rw [triple_swap hp.int hq.int hr] at hJ
  have capQ := local_cap hq hp hr hη hh he hhη hη1 ht hP hJ (by linarith)
  exact step_shift hp hq hh he capP capQ hη (by linarith) (by linarith) (by linarith)

end TerminalDensity.LocalAdd
