import CutOverlaps.PlaceSelectBalanceCharge

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

/-- One polynomial loss covers the number of prefixes, all
possible multiplicity vectors, and the loss of discarding half. -/
def loss (k n : ℕ) : ℝ := 2 * ((n:ℝ)+1)^(k+1)

theorem loss_ge (k n : ℕ) : 2 ≤ loss k n :=
  le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))

theorem sublinear (k : ℕ) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (loss k n) ≤ δ * n := by
  filter_upwards [polynomial (show (0:ℝ) < 1/2 by norm_num) (Real.one_lt_exp_iff.mpr h)
    (d:=1) (by decide) (k+1)] with n p
  rw [Nat.div_one] at p
  have b : loss k n ≤ Real.exp δ ^ n := by unfold loss; linarith
  have t := Real.log_le_log (lt_of_lt_of_le (by norm_num) (loss_ge _ _)) b
  rwa [Real.log_pow,Real.log_exp,mul_comm] at t

variable [Fintype A] [Nonempty A]

theorem typical (c : Core F K) (s : ℝ) (n : ℕ) :
    ∃ W w, Pool F W w ∧ w.length = n ∧
      Z K F s n ≤ loss (Fintype.card A) n * ((W.card:ℝ) * ‖lin q w‖^s) := by
  obtain ⟨U,len,inj,eq⟩ := representatives F (U := level F n) (fun w => w.length = n)
    (fun _ h => (mem_level F).mp h)
  obtain ⟨b,W,sub,same,high⟩ := charge U (fun w => scale K (read F w)^s) (label n)
    (fun i hi => fit (len i hi).le)
  have tot : Z K F s n = ∑ w ∈ U, scale K (read F w)^s := by
    rw [Z,part,←eq,Finset.sum_image inj]
  rw [←tot,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at high
  have live : W.Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty,mul_zero] at high
    exact (c.Z_pos s n).not_ge high
  obtain ⟨w,hw⟩ := live
  have pool : Pool F W w := ⟨⟨w,hw⟩,inj.mono sub,fun i hi => perm (same i hi) (same w hw)⟩
  refine ⟨W,w,pool,len w (sub hw),high.trans ?_⟩
  have mass : (∑ i ∈ W, scale K (read F i)^s) = (W.card:ℝ)*‖lin q w‖^s := by
    rw [Finset.sum_congr rfl (g := fun _ => ‖lin q w‖^s)
      (fun i hi => by rw [size c i,lin_eq q (pool.same i hi)]),Finset.sum_const,nsmul_eq_mul]
  rw [mass]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [loss,pow_succ,←mul_assoc,mul_comm (2:ℝ),mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])

end Balance

end CutOverlaps.History.Sets.Guard
