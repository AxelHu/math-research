import CutOverlaps.RowPayment

/-! Telescope one clipped clock. The first D offsets are recentered at the
known shifted label of zero, so the launch price does not depend on the
length of the preceding spelling. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Cells
variable (θ : K → Fin 3) (j : Fin m) (P : Measure (Samples q)) [IsProbabilityMeasure P]

def startDiff (i : ℕ) (x : Samples q) :=
  a.clippedTag s c q θ j i x - (Reference.grid θ).cell (a.rowTick s c q j i x) 0

def startFee (K : Type*) [Fintype K] (D : ℕ) :=
  Tariff.width K D + Tariff.dim K*3

theorem start_size (norm : normalized s c) {i D : ℕ} (hi : i ≤ D) (x : Samples q) :
    Tariff.size (a.startDiff s c q θ j i x) ≤ Tariff.dim K * (1+(2:ℝ)^D*2) := by
  let u := a.rowTick s c q j i x
  let r := a.productAt s c q j.val x
  let z := a.location s c q j x
  have small : ‖z‖ ≤ r.ratio :=
    (le_add_of_nonneg_right (a.productAt s c q (j.val+1) x).pos.le).trans
      (a.location_paid s c q x norm j)
  have le : u ≤ D + r.level := by
    change a.rowTick s c q j i x ≤ D + a.tickAt s c q j.val x
    unfold rowTick
    omega
  change Tariff.size ((Reference.grid θ).cell u z - (Reference.grid θ).cell u 0) ≤ _
  rw [shift_label,shift_label]
  apply (Tariff.difference u (z-physical θ) (0-physical θ)).trans
  rw [dist_sub_right,dist_zero_right]
  apply mul_le_mul_of_nonneg_left _ Tariff.dim_nn
  apply add_le_add le_rfl
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) small
    (norm_nonneg _) (by positivity)).trans ?_
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left r.rounded.2 (by positivity)

theorem start_bound (norm : normalized s c) {i D : ℕ} (hi : i ≤ D) :
    a.rowPrice s c q θ j P i ≤ startFee K D := by
  let E := a.prefixInfo s c q j
  let Z := a.startDiff s c q θ j i
  let g := a.clippedTag s c q θ j i
  have recovers : (E.pair (label Z)).refines (label g) := by
    intro x y hy
    have eq : a.startDiff s c q θ j i y = a.startDiff s c q θ j i x := hy.2
    rwa [startDiff,startDiff,prefix_tick hy.1,sub_left_inj] at eq
  have unpaid := Shared.signal P (label g) E (label Z)
  rw [Shared.known P recovers,zero_add] at unpaid
  have e : E.refines (blank _) := by
    intro x
    rw [blank_at]
    exact Set.subset_univ _
  have gross := Packet.subcode P Z (Tariff.code D) (Tariff.code_pos D) ((Tariff.valid_code D).2 _)
  simp_rw [Tariff.code_length] at gross
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_div,
    integral_const,probReal_univ,one_smul] at gross
  refine (unpaid.trans (entropy_mono P MeasurableSet.univ _ e)).trans
    (gross.trans (add_le_add le_rfl ?_))
  rw [div_le_iff₀ (by positivity)]
  have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
    (show (fun x => Tariff.size (Z x)) ≤ fun _ => Tariff.dim K*(1+(2:ℝ)^D*2) from
      a.start_size s c q θ j norm hi)
  rw [integral_const,probReal_univ,one_smul] at h
  apply h.trans
  rw [mul_assoc]
  have large : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith only [large]) Tariff.dim_nn

def lastTag (x : Samples q) := a.tag s c q θ j x (a.tickAt s c q (j.val+1) x)

def lastPrice := entropy P Set.univ (label (a.lastTag s c q θ j)) (a.prefixInfo s c q j)

omit [IsProbabilityMeasure P] in
theorem stopped {T : ℕ} (room : ∀ x, a.tickAt s c q (j.val+1) x ≤ T) (i : ℕ) :
    a.rowPrice s c q θ j P (T+i) = a.lastPrice s c q θ j P := by
  have e : a.clippedTag s c q θ j (T+i) = a.lastTag s c q θ j := by
    funext x
    rw [clippedTag,rowTick,min_eq_right ((room _).trans (Nat.le_add_right T i)),
      max_eq_right (a.tick_mono s c q x (Nat.le_succ j.val))]
    rfl
  rw [rowPrice,e]
  rfl

theorem row_telescope (norm : normalized s c) (D T : ℕ)
    (room : ∀ x, a.tickAt s c q (j.val+1) x ≤ T) :
    D*(a.lastPrice s c q θ j P - startFee K D) ≤
      Ledger.total P T (fun t x => a.payment s c q θ D t x j) := by
  have b := sum_le_sum (s := range T) fun t _ => a.paid_step s c q θ D t j P
  rw [Ledger.slide] at b
  apply le_trans _ b
  have ind := sum_le_sum (s := range D) fun i hi => sub_le_sub
    (show a.lastPrice s c q θ j P ≤ a.lastPrice s c q θ j P from le_rfl)
    (a.start_bound s c q θ j P norm (mem_range.mp hi).le)
  simp only [sum_const,card_range,nsmul_eq_mul] at ind
  simpa only [a.stopped s c q θ j P room] using ind

end CutOverlaps.Dictionary.Layout
