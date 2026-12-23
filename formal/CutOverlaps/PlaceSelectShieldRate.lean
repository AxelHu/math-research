import CutOverlaps.PacketGainTraceReserve
import CutOverlaps.PlaceSelectGuardReturns

/-! Propagation from a disk of exponentially small radius. The
constant is uniform over all centers in the compact observation set. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open CutOverlaps.Zeros CutOverlaps.Segment

theorem translated_peak {r δ M : ℝ} {J : Set ℂ} {n L : ℕ} {g : ℂ → ℂ} {u : ℂ}
    (pos : 0 < r) (small : 8*r ≤ 1)
    (room : closedBall u (33*r) ⊆ J) (bounds : Bounded J g M)
    (positive : 0 < n) (peak : Peak g M r u n)
    (segment : δ ∈ Ioc (0:ℝ) r) (price : Segment.cost δ ≤ (2:ℝ)^L) :
    ∃ t ∈ closedBall u δ, M ≤ (2:ℝ)^((2*L+5)*n) * ‖g t‖ := by
  let H (z : ℂ) := g (z+u)
  let T := (fun z : ℂ => z+u) ⁻¹' J
  have sub : closedBall ((0:ℝ):ℂ) (33*r) ⊆ T := by
    intro z hz
    apply room
    simpa only [mem_closedBall,dist_add_self_left,Complex.ofReal_zero,dist_zero_right] using hz
  have ok : Bounded T H M := by
    refine ⟨bounds.pos,bounds.smooth.comp (differentiableOn_id.add_const u) (mapsTo_preimage _ _),
      fun _ hz => bounds.bound _ hz⟩
  have high : Peak H M r ((0:ℝ):ℂ) n := by
    obtain ⟨z,hz,rank⟩ := peak
    refine ⟨z-u,?_,?_⟩
    · simpa [mem_closedBall,dist_eq_norm] using hz
    simpa [H] using rank
  obtain ⟨t,ht,top⟩ := real_peak pos small sub ok positive high segment price
  refine ⟨(t:ℂ)+u,?_,top⟩
  simpa [mem_closedBall,dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2

private theorem sample_cost {r : ℝ} (pos : 0 < r) :
    ∃ L : ℕ, ∀ d : ℕ, ∃ δ ∈ Ioc (0:ℝ) r, δ ≤ period d ∧ Segment.cost δ ≤ (2:ℝ)^(L+d) := by
  obtain ⟨L,hL⟩ := to_dyadic (max (Segment.cost r) (2 * Real.exp 1))
  refine ⟨L,fun d => ?_⟩
  rcases le_total r (period d) with h|h
  · exact ⟨r,⟨pos,le_rfl⟩,h,((le_max_left _ _).trans hL).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))⟩
  refine ⟨period d,⟨period_pos _,h⟩,le_rfl,?_⟩
  rw [Segment.cost,period,tolerance_nat,one_div,inv_pow,div_inv_eq_mul,pow_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) (by positivity)

private theorem rank_cost (L d a b : ℕ) :
    (2*(L+d)+5)*a*(b+1)+1 ≤ ((2*L+7)*a*(b+1)+1)*(d+1) := by
  have base : 2*(L+d)+5 ≤ (2*L+7)*(d+1) := by nlinarith
  apply (Nat.add_le_add_right
    (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_right a base)) 1).trans
  nlinarith

theorem disk_transfer (compact : IsCompact U) (conn : IsPreconnected U)
    (live : U.Nonempty) (room : U ⊆ interior V) (b : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ d n : ℕ, 0 < n → ∀ u : ℂ, u ∈ U →
      ∀ F : ℂ → ℂ, Bounded V F ((2:ℝ)^b) →
      (∀ t ∈ closedBall u (period d), ‖F t‖ ≤ period (K*(d+1)*n)) →
      ∀ z ∈ U, ‖F z‖ ≤ period n := by
  obtain ⟨r,a,Y,data⟩ := layout compact conn live room
  obtain ⟨L,price⟩ := sample_cost data.radius
  refine ⟨(2*L+7)*a*(b+1)+1,by omega,?_⟩
  intro d n positive u center F bound small z hz
  obtain ⟨δ,seg,size,bill⟩ := price d
  by_contra! large
  have rank := initial_rank b positive large
  have pos := Nat.mul_pos (Nat.succ_pos b) positive
  have seed : Peak F ((2:ℝ)^b) r z ((b+1)*n) :=
    ⟨z,mem_closedBall_self data.radius.le,rank⟩
  have peak := (data.transfer _ hz _ center).forward _ _ bound _ pos seed
  obtain ⟨t,ht,high⟩ := translated_peak data.radius data.small (data.room _ center) bound
    (Nat.mul_pos data.cost pos) peak seg bill
  let C := (2*(L+d)+5)*a*(b+1)
  have one : 1 ≤ (2:ℝ)^(C*n) * ‖F t‖ := by
    unfold C
    rw [mul_assoc,mul_assoc]
    exact (one_le_pow₀ (by norm_num)).trans high
  have tiny := small t (closedBall_subset_closedBall size ht)
  exact excessive positive one (tiny.trans (History.Jet.anti
    (Nat.mul_le_mul_right n (rank_cost L d a b))))

end CutOverlaps.History.Sets.Shield
