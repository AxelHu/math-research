import TerminalDensity.LocalAdd.Partition

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {P Q : ℝ → ℝ} {n : ℕ} {h C η : ℝ}

/-- Lower and upper brackets on the same overlap average.
The lower bracket uses intervals of a partition, the upper one
uses translated intervals of exactly that same length. -/
theorem near_product_bounds (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (he : (n : ℝ)*h = 1) (hc : Cap P h C) (hd : Cap Q h C) :
    C*h*(mass P + mass Q - C) ≤ mass (fun x => P x * nearAvg Q h x) ∧
      mass (fun x => P x * nearAvg Q h x) ≤ 2*h*C*mass P := by
  refine ⟨?_, near_product_le hp hq hh hd⟩
  have hs := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => near_cell hp hq hh hc hd (i*h))
  have ha : ∀ x ∉ Icc (0 : ℝ) 1, P x * nearAvg Q h x = 0 := fun x hx => by
    rw [hp.out x hx, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    block_sum hp.int hp.out he, block_sum hq.int hq.out he,
    block_sum (near_product_int hp hq hh hd) ha he, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_left_comm (n : ℝ) C h, he, mul_one] at hs
  exact hs

theorem bracket (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (he : (n : ℝ)*h = 1) (hc : Cap P h C) (hd : Cap Q h C) :
    ∃ t : ℝ, |t| ≤ h ∧ C*(mass P + mass Q - C)/2 ≤ cross P Q t ∧
      cross P Q t ≤ C*mass P := by
  obtain ⟨t, ht, heq⟩ := avg_shift hp hq hh
  change 2*h*cross P Q t = mass (fun x => P x * nearAvg Q h x) at heq
  obtain ⟨hlo,hhi⟩ := near_product_bounds hp hq hh he hc hd
  rw [← heq] at hlo hhi
  exact ⟨t, abs_le.mpr ht, le_of_mul_le_mul_left (by linarith only [hlo]) hh,
    le_of_mul_le_mul_left (by linarith only [hhi]) hh⟩

theorem step_shift (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (he : (n : ℝ)*h = 1) (hc : Cap P h C) (hd : Cap Q h C)
    (hη : 0 < η) (hl : η ≤ C) (hu : C ≤ 1-η)
    (hs : C+2*η ≤ mass P + mass Q) :
    ∃ t : ℝ, |t| ≤ h ∧ η^2 ≤ cross P Q t ∧
      cross P Q t ≤ mass P - 2*η^2 := by
  obtain ⟨t, ht, hlo, hhi⟩ := bracket hp hq hh he hc hd
  have hhq := hq.total hd he
  have hsum : 2*η ≤ mass P + mass Q - C := by linarith
  have hpos : 2*η ≤ mass P := by linarith
  have hm := mul_le_mul hl hsum (by positivity) (hη.le.trans hl)
  have hdrop := mul_le_mul (show η ≤ 1-C by linarith) hpos (by positivity)
    (show 0 ≤ 1-C by linarith)
  exact ⟨t, ht, by linarith only [hm,hlo], by linarith only [hhi,hdrop]⟩

end TerminalDensity.LocalAdd
