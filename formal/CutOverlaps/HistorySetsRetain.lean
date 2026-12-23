import CutOverlaps.HistorySetsSpread

/-! Any polynomial-weight retention contains at least two
distinct maps at every sufficiently large original length. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

theorem polynomial {c q : ℝ} (hc : 0 < c) (hq : 1 < q) (hd : 0 < d) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^k < c * q^(n/d) := by
  have small := (tendsto_pow_const_div_const_pow_of_one_lt k hq).const_mul ((2*(d:ℝ))^k)
  rw [mul_zero] at small
  have div : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    exact (eventually_ge_atTop (a*d)).mono fun _ h => (Nat.le_div_iff_mul_le hd).mpr h
  filter_upwards [div.eventually (small.eventually_lt_const hc),
    div.eventually (eventually_ge_atTop 1)] with n low pos
  have bound : (n:ℝ)+1 ≤ 2*d*(n/d:ℕ) := by
    have ineq : n + 1 ≤ 2*d*(n/d) := by
      have h := Nat.lt_mul_div_succ n hd
      have step : d*(n/d+1) ≤ d*(2*(n/d)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_left_comm d 2,←mul_assoc] at step
      exact Nat.le_trans h step
    exact_mod_cast ineq
  rw [←mul_div_assoc,←mul_pow] at low
  exact (pow_le_pow_left₀ (by positivity) bound k).trans_lt
    ((div_lt_iff₀ (pow_pos (one_pos.trans hq) _)).mp low)

theorem Core.retained (c : Core F K) (hs : 0 ≤ s) {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ E ⊆ level F n,
      C * Z K F s n ≤ ((n:ℝ)+1)^k * part E (scale K) s → 2 ≤ E.card := by
  obtain ⟨d,hd,δ,live,_,spread⟩ := c.spread
  have gain := lt_add_of_pos_right (1:ℝ) (Real.rpow_pos_of_pos live s)
  filter_upwards [polynomial hC gain hd k] with n large
  intro E sub keep
  by_contra! small
  have nz : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at keep
    simp only [part,Finset.sum_empty,mul_zero] at keep
    exact (mul_pos hC (c.Z_pos s n)).not_ge keep
  obtain ⟨a,ha⟩ := nz
  have eq : E = {a} := by
    ext b
    simp only [Finset.mem_singleton]
    exact ⟨fun hb => Finset.card_le_one_iff.mp (by omega : E.card ≤ 1) hb ha,by rintro rfl; exact ha⟩
  rw [eq,part,Finset.sum_singleton] at keep
  have gt := mul_lt_mul_of_pos_right large (Real.rpow_pos_of_pos (c.pos (sub ha)) s)
  rw [mul_assoc] at gt
  exact gt.not_ge ((mul_le_mul_of_nonneg_left (spread _ hs _ _ (sub ha)) hC.le).trans keep)

end CutOverlaps.History.Sets
