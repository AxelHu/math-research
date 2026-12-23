import CutOverlaps.HistoryGuardActive

/-! An archimedean place that is isometric on every slope sees
a translation disk of radius O(n). A unit cell therefore costs
only a polynomial number of choices. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

open Metric

theorem cell {ι : Type*} (E : Finset ι) (T : Finset ℂ) (ne : E.Nonempty)
    (f : ι → ℂ) (d : ℝ) (cover : ∀ x ∈ E, ∃ b ∈ T, dist (f x) b ≤ d) :
    ∃ H ⊆ E, (∀ x ∈ H, ∀ y ∈ H, dist (f x) (f y) ≤ d+d) ∧ E.card ≤ T.card * H.card := by
  choose! g hit near using cover
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,_,big⟩ := T.exists_max_image (fun b => (E.filter fun x => g x = b).card)
    ⟨g x,hit x hx⟩
  refine ⟨E.filter (fun x => g x = b),Finset.filter_subset _ _,?_,?_⟩
  · intro x hx y hy
    obtain ⟨ex,fx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ey,fy⟩ := Finset.mem_filter.mp hy
    refine (dist_triangle _ b _).trans (add_le_add ?_ ?_)
    · rw [←fx]
      exact near x ex
    rw [dist_comm,←fy]
    exact near y ey
  rw [Finset.card_eq_sum_card_fiberwise hit]
  exact (Finset.sum_le_sum big).trans_eq (by simp)

theorem cluster {ι : Type*} {B : ℝ} :
    ∀ᶠ x : ℝ in atTop, ∀ E : Finset ι, E.Nonempty → ∀ f : ι → ℂ,
      (∀ u ∈ E, ‖f u‖ ≤ x*B) →
      ∃ H ⊆ E, (∀ u ∈ H, ∀ w ∈ H, dist (f u) (f w) ≤ 2) ∧
        (E.card : ℝ) ≤ (x+1)^3 * H.card := by
  obtain ⟨C,net⟩ := Cap.square (isCompact_closedBall (0:ℂ) B)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop C] with x large room
  intro E ne f bd
  have p := zero_lt_one.trans large
  obtain ⟨T,cov,cost⟩ := net x⁻¹ (inv_pos.mpr p) (inv_lt_one_of_one_lt₀ large)
  let g := fun u => f u / (x:ℂ)
  have hit (u) (hu : u ∈ E) : g u ∈ closedBall (0:ℂ) B := by
    rw [mem_closedBall,dist_zero_right]
    dsimp [g]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p,mul_comm]
    exact bd u hu
  obtain ⟨H,sub,close,count⟩ := cell E T ne g x⁻¹ (fun u hu => cov _ (hit u hu))
  refine ⟨H,sub,?_,?_⟩
  · intro u hu w hw
    have h := close u hu w hw
    unfold g at h
    rw [dist_eq_norm,←sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p,
      add_mul,inv_mul_cancel₀ p.ne'] at h
    rw [dist_eq_norm]
    exact h.trans_eq (by norm_num)
  rw [Real.rpow_two,inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos p _)] at cost
  have card := cost.trans (mul_le_mul_of_nonneg_right room (sq_nonneg x))
  rw [←pow_succ'] at card
  refine (show (E.card : ℝ) ≤ (T.card : ℝ)*H.card by exact_mod_cast count).trans ?_
  exact mul_le_mul_of_nonneg_right
    (card.trans (pow_le_pow_left₀ p.le (le_add_of_nonneg_right zero_le_one) 3)) (Nat.cast_nonneg _)

end CutOverlaps.History.Sets.Guard
