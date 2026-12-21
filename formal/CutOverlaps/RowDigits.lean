import CutOverlaps.RowClock

/-! The price of a clipped observation can be charged to its new
binary digits. On interior starts these are exactly the residuals
quoted by the independent model, including for negative coordinates. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Tariff
open Transfer

theorem digit_price (x : ℝ) (d : ℕ) :
    |((⌊(2:ℝ)^d*x⌋ - (2:ℤ)^d * ⌊x⌋:ℤ):ℝ)| ≤ 2^d := by
  have low : (2:ℤ)^d*⌊x⌋ ≤ ⌊(2:ℝ)^d*x⌋ := by
    rw [Int.le_floor]
    push_cast
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)
  have high := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) (by positivity : 0 < (2:ℝ)^d)
  rw [abs_of_nonneg (show (0:ℝ) ≤ ((⌊(2:ℝ)^d*x⌋-(2:ℤ)^d*⌊x⌋:ℤ):ℝ) by
    exact_mod_cast sub_nonneg.mpr low)]
  push_cast
  linarith only [Int.floor_le ((2:ℝ)^d*x),high]

theorem digit_size {K : Type*} [Fintype K] (θ : K → Fin 3) (z : Space K)
    {u v D : ℕ} (lo : u ≤ v) (hi : v ≤ u+D) :
    size (fun i => (Reference.grid θ).cell v z i -
      (2:ℤ)^(v-u)*(Reference.grid θ).cell u z i) ≤ dim K*2^D := by
  have h (i : K) :
      |(((Reference.grid θ).cell v z i -
        (2:ℤ)^(v-u)*(Reference.grid θ).cell u z i : ℤ):ℝ)| ≤ 2^D := by
    rw [Layout.shift_label,Layout.shift_label,Natural.label,Natural.label]
    nth_rw 1 [←Nat.sub_add_cancel lo]
    rw [pow_add,mul_assoc]
    exact (digit_price _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (sum_le_sum fun i _ => div_le_div_of_nonneg_right (h i) log_two_pos.le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,dim]
  ring

end CutOverlaps.Dictionary.Tariff

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Cells Tariff
variable (θ : K → Fin 3) (j : Fin m) (D t : ℕ) (x : Samples q)

def digits := fun i => a.clippedTag s c q θ j (t+D) x i -
  (2:ℤ)^(a.rowTick s c q j (t+D) x - a.rowTick s c q j t x) * a.clippedTag s c q θ j t x i

theorem digits_size :
    size (a.digits s c q θ j D t x) ≤ Tariff.dim K*2^D := by
  apply digit_size θ (a.location s c q j x)
  all_goals unfold rowTick; omega

theorem digits_zero
    (h : a.rowTick s c q j (t+D) x = a.rowTick s c q j t x) :
    a.digits s c q θ j D t x = 0 := by
  funext i
  simp only [digits,clippedTag,h,Nat.sub_self,pow_zero,one_mul,sub_self,Pi.zero_apply]

theorem digits_true (h : a.current s c q x D t j) :
    a.digits s c q θ j D t x = a.residual s c q θ D t j x := by
  funext i
  simp only [digits,clippedTag,h.row_ticks.1,h.row_ticks.2,Nat.add_sub_cancel_left,residual_eq]

theorem reads_digits :
    ((a.rowInfo s c q θ j t).pair (label (a.digits s c q θ j D t))).refines
      (label (a.clippedTag s c q θ j (t+D))) := by
  intro y z hz
  have e : a.digits s c q θ j D t z = a.digits s c q θ j D t y := hz.2
  have b : a.clippedTag s c q θ j t z = a.clippedTag s c q θ j t y := hz.1.2
  change a.clippedTag s c q θ j (t+D) z = a.clippedTag s c q θ j (t+D) y
  funext i
  simpa only [digits,prefix_tick hz.1.1,b,sub_left_inj] using congrFun e i

variable (P : Measure (Samples q)) [IsProbabilityMeasure P]

def rowPrice (u : ℕ) :=
  entropy P Set.univ (label (a.clippedTag s c q θ j u)) (a.prefixInfo s c q j)

theorem row_step :
    a.rowPrice s c q θ j P (t+D) - a.rowPrice s c q θ j P t ≤
      ∫ y, Ledger.cost P (a.rowInfo s c q θ j t) (a.digits s c q θ j D t) y ∂P := by
  rw [Ledger.integrate_cost]
  let f := label (a.clippedTag s c q θ j (t+D))
  let h := a.rowInfo s c q θ j t
  let z := label (a.digits s c q θ j D t)
  have e : entropy P Set.univ f (h.pair z) = 0 :=
    Shared.known P (a.reads_digits s c q θ j D t)
  exact sub_le_iff_le_add.mpr ((Shared.signal P f (a.prefixInfo s c q j)
    (label (a.clippedTag s c q θ j t))).trans (add_le_add
      (by simpa only [e,zero_add] using Shared.signal P f h z) le_rfl))

theorem idle_cost (live : 0 < P.real ((a.rowInfo s c q θ j t).atPoint x))
    (h : a.rowTick s c q j (t+D) x = a.rowTick s c q j t x) :
    Ledger.cost P (a.rowInfo s c q θ j t) (a.digits s c q θ j D t) x = 0 := by
  let d := Kernel.sample P ((a.rowInfo s c q θ j t).atPoint x)
  let z := fun i => a.digits s c q θ j D t (d.value i)
  have e (i) : z i = 0 := by
    have hy : d.value i ∈ (a.rowInfo s c q θ j t).atPoint x :=
      Kernel.supported P _ live i
    apply a.digits_zero
    rw [prefix_tick hy.1,prefix_tick hy.1,h]
  change entropy d.mass Set.univ (label z) (blank _) = 0
  exact Shared.known _ fun i k _ => (e k).trans (e i).symm

end CutOverlaps.Dictionary.Layout
