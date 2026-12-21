import TerminalDensity.LocalAdd.Array
import TerminalDensity.LocalAdd.Compact
import TerminalDensity.First

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

/-- Primitive limits are stable under the finite linear combinations
appearing in the angular, spatial and activity bounds. -/
structure Track (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  old : ∀ n x y, IntervalIntegrable (f n) volume x y
  new : ∀ x y, IntervalIntegrable g volume x y
  conv : ∀ x, Tendsto (fun n => prim (f n) x) atTop (𝓝 (prim g x))

namespace Track
variable {f k : ℕ → ℝ → ℝ} {g u : ℝ → ℝ}

theorem profiles (hf : ∀ n, Profile (f n)) (hg : Profile g)
    (hc : ∀ x, Tendsto (fun n => prim (f n) x) atTop (𝓝 (prim g x))) :
    Track f g :=
  ⟨fun n => (hf n).ii,hg.ii,hc⟩

theorem fixed (c : ℝ) : Track (fun _ _ => c) (fun _ => c) :=
  ⟨fun _ _ _ => intervalIntegrable_const,fun _ _ => intervalIntegrable_const,
    fun _ => tendsto_const_nhds⟩

theorem add (hf : Track f g) (hk : Track k u) :
    Track (fun n x => f n x + k n x) (fun x => g x + u x) := by
  refine ⟨fun n x y => (hf.old n x y).add (hk.old n x y),
    fun x y => (hf.new x y).add (hk.new x y),?_⟩
  intro x
  unfold prim
  simp_rw [intervalIntegral.integral_add (hf.old _ 0 x) (hk.old _ 0 x)]
  rw [intervalIntegral.integral_add (hf.new 0 x) (hk.new 0 x)]
  exact (hf.conv x).add (hk.conv x)

theorem times (hf : Track f g) (c : ℝ) :
    Track (fun n x => c * f n x) (fun x => c * g x) := by
  refine ⟨fun n x y => (hf.old n x y).const_mul _,
    fun x y => (hf.new x y).const_mul _,?_⟩
  intro x
  simp only [prim,intervalIntegral.integral_const_mul]
  exact (hf.conv x).const_mul c

theorem total {A : ℕ → ℕ → ℝ → ℝ} {B : ℕ → ℝ → ℝ}
    (h : ∀ i, Track (A i) (B i)) (p : ℕ) :
    Track (fun n => rate p (fun i => A i n)) (rate p B) := by
  induction p with
  | zero => simpa only [rate, Finset.range_zero, Finset.sum_empty] using fixed 0
  | succ p ih =>
    have hs (V : ℕ → ℝ → ℝ) : rate (p+1) V = fun x => rate p V x + V p x := by
      ext x
      simp only [rate, Finset.sum_range_succ]
    simp_rw [hs]
    exact ih.add (h p)

theorem deriv (hf : Track f g) :
    ∀ᵐ y : ℝ, HasDerivAt (prim g) (g y) y := by
  have ha (n : ℕ) : ∀ᵐ y : ℝ, y ∈ Icc (-(n : ℝ)) n → HasDerivAt (prim g) (g y) y := by
    have hb := (hf.new (-n) n).ae_hasDerivAt_integral
    rw [uIcc_of_le (neg_le_self (Nat.cast_nonneg n))] at hb
    filter_upwards [hb] with y hy
    exact fun hx => hy hx 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg n),Nat.cast_nonneg n⟩
  filter_upwards [ae_all_iff.mpr ha] with y hy
  obtain ⟨n,hn⟩ := exists_nat_gt |y|
  exact hy n (abs_le.mp hn.le)

theorem mono (hf : Track f g) (hk : Track k u) (h : ∀ n x, f n x ≤ k n x) :
    ∀ᵐ y : ℝ, g y ≤ u y := by
  filter_upwards [hf.deriv,hk.deriv] with y h₁ h₂
  suffices 0 ≤ u y - g y from sub_nonneg.mp this
  refine right_slope (h₂.sub h₁) (by linarith : y < y+1) ?_
  intro x hx
  have hb := le_of_tendsto_of_tendsto' ((hf.conv x).sub (hf.conv y))
    ((hk.conv x).sub (hk.conv y)) fun n => by
      change prim (f n) x - prim (f n) y ≤ prim (k n) x - prim (k n) y
      rw [prim,prim,prim,prim,intervalIntegral.integral_interval_sub_left
        (hf.old n 0 x) (hf.old n 0 y),intervalIntegral.integral_interval_sub_left
        (hk.old n 0 x) (hk.old n 0 y)]
      exact intervalIntegral.integral_mono_on hx.1.le (hf.old n _ _) (hk.old n _ _)
        (fun u _ => h n u)
  simp only [Pi.sub_apply]
  linarith only [hb]

end Track

end TerminalDensity.LocalAdd
