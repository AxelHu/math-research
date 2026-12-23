import CutOverlaps.HistoryInterpolationTaylor

/-! A derivative estimate and one exact value at zero give the
whole remainder bound, including its Lipschitz seminorm. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {d n m : ℕ} {x y r K M H : ℝ} {f g h : ℝ → ℝ}

def residue (f : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) :=
  f x - Jet.taylor f a (n+1) x

theorem of_slope (p : 0 ≤ r) (start : h 0 = 0)
    (diff : ∀ t ∈ seg, DifferentiableAt ℝ h t)
    (bound : ∀ t ∈ seg, |deriv h t| ≤ r) : ChartBound h r := by
  have lip (x) (hx : x ∈ seg) (y) (hy : y ∈ seg) : |h x-h y| ≤ r*|x-y| := by
    obtain ⟨t,ht,e⟩ := Jet.secant (f := h)
      (fun z hz => (diff z hz).differentiableWithinAt) hy hx
    rw [e,abs_mul]
    exact mul_le_mul_of_nonneg_right (bound t ht) (abs_nonneg _)
  refine ⟨?_,lip⟩
  intro x hx
  have v := lip x hx 0 zero
  rw [start,sub_zero,sub_zero,abs_of_nonneg hx.1] at v
  exact v.trans (mul_le_of_le_one_right p hx.2)

theorem remainder (an : AnalyticOnNhd ℝ f seg)
    (bound : ∀ t ∈ seg, |iteratedDeriv (n+2) f t| ≤ M)
    (diff : ∀ t ∈ seg, DifferentiableAt ℝ g t)
    (loc : MapsTo g seg seg) (lip : ∀ t ∈ seg, |deriv g t| ≤ 1)
    (width : ∀ t ∈ seg, |g t-g 0| ≤ H)
    (p : 0 ≤ r) (cost : M*H^(n+1) ≤ r) :
    ChartBound (fun t => residue f (g 0) n (g t)) r := by
  let a := g 0
  have reg (u) (hu : u ∈ seg) : DifferentiableAt ℝ (residue f a n) u :=
    (an u hu).differentiableAt.sub (Jet.taylor_diff f a u n).differentiableAt
  refine of_slope p (by simp only [residue,Jet.taylor_center,sub_self])
    (fun t ht => (reg _ (loc ht)).comp t (diff t ht)) ?_
  intro t ht
  have sub := uIcc_subset_Icc (loc zero) (loc ht)
  have fee := Jet.derivative_error (f := f) (M := M) n (an.mono sub)
    (fun _ hu => bound _ (sub hu))
  change |deriv (residue f a n ∘ g) t| ≤ _
  rw [deriv_comp t (reg _ (loc ht)) (diff t ht),abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (lip _ ht)).trans ?_
  have mn := (abs_nonneg _).trans (bound 0 zero)
  unfold residue
  rw [deriv_fun_sub (an _ (loc ht)).differentiableAt (Jet.taylor_diff _ _ _ _).differentiableAt]
  exact fee.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (width _ ht) _) mn).trans cost)

end CutOverlaps.History.Cylinder
