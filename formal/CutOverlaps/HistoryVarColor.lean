import CutOverlaps.HistoryVarSafe

/-! A neutral archimedean observation uses a finite grid. Keep the
whole law and report the cell, so that no class has to be discarded. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

open Metric

abbrev Color (n k : ℕ) := Fin ((n+1)^k)

theorem palette (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ g : ℂ → Color n 3, ∀ x y : ℂ,
      ‖x‖ ≤ n*B → ‖y‖ ≤ n*B → g x = g y → dist x y ≤ 2 := by
  obtain ⟨C,net⟩ := Cap.square (isCompact_closedBall (0:ℂ) B)
  have go := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [go.eventually (eventually_gt_atTop 1),go.eventually
    (eventually_ge_atTop C)] with n large room
  let t : ℝ := n
  have h : 1 < t := large
  have p := zero_lt_one.trans h
  obtain ⟨T,cov,cost⟩ := net t⁻¹ (inv_pos.mpr p) (inv_lt_one_of_one_lt₀ h)
  rw [Real.rpow_two,inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos p _)] at cost
  have card := cost.trans (mul_le_mul_of_nonneg_right (show C ≤ t from room) (sq_nonneg t))
  rw [←pow_succ'] at card
  have enough : T.card ≤ (n+1)^3 := by
    have le := card.trans (pow_le_pow_left₀ p.le (le_add_of_nonneg_right zero_le_one) 3)
    unfold t at le
    exact_mod_cast le
  let code := fun y : ↥T => Fin.castLE enough (T.equivFin y)
  let point := fun x : ℂ => x / (t:ℂ)
  have seek : ∀ x : ℂ, ‖x‖ ≤ n*B → ∃ b : ↥T, dist (point x) b ≤ t⁻¹ := by
    intro x bound
    have hit : point x ∈ closedBall (0:ℂ) B := by
      rw [mem_closedBall,dist_zero_right]
      dsimp only [point]
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p,mul_comm]
      exact bound
    obtain ⟨b,hb,yes⟩ := cov _ hit
    exact ⟨⟨b,hb⟩,yes⟩
  refine ⟨fun x => if hx : ‖x‖ ≤ n*B then code (seek x hx).choose
    else ⟨0,by positivity⟩,?_⟩
  intro x y hx hy eq
  simp only [dif_pos hx,dif_pos hy] at eq
  have same : (seek x hx).choose = (seek y hy).choose :=
    T.equivFin.injective (Fin.ext (congrArg (fun a : Color n 3 => a.val) eq))
  have near := (seek y hy).choose_spec
  rw [←same,dist_comm] at near
  have bound := (dist_triangle _ _ _).trans (add_le_add (seek x hx).choose_spec near)
  dsimp only [point] at bound
  rw [dist_eq_norm,←sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_le_iff₀ p,add_mul,inv_mul_cancel₀ p.ne'] at bound
  rw [dist_eq_norm]
  exact bound.trans_eq (by norm_num)

end CutOverlaps.History.Sets.Variation
