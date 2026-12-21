import TerminalDensity.Limit

/-! Sums of the actual rank densities and their primitives. -/

open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace TerminalDensity

def rate (p : ℕ) (F : ℕ → ℝ → ℝ) (u : ℝ) : ℝ := ∑ i ∈ Finset.range p, F i u

def cum (p : ℕ) (F : ℕ → ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, prim (F i) u

@[simp] theorem cum_zero (p : ℕ) (F : ℕ → ℝ → ℝ) : cum p F 0 = 0 := by
  simp [cum]

theorem rate_integrable {F : ℕ → ℝ → ℝ} (hf : ∀ i, Profile (F i)) (p : ℕ) (x y : ℝ) :
    IntervalIntegrable (rate p F) volume x y := by
  have h := IntervalIntegrable.sum (Finset.range p) (f := F) (fun i _ => (hf i).ii x y)
  have he : rate p F = ∑ i ∈ Finset.range p, F i := by
    ext
    simp [rate]
  exact he.symm ▸ h

theorem cum_diff {F : ℕ → ℝ → ℝ} (hf : ∀ i, Profile (F i)) (p : ℕ) (x y : ℝ) :
    cum p F y - cum p F x = ∫ t in x..y, rate p F t := by
  unfold cum rate
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hf i).ii x y), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => (hf i).diff x y)

theorem cum_lip {F : ℕ → ℝ → ℝ} (hf : ∀ i, Profile (F i)) (p : ℕ) :
    LipschitzWith (p : ℝ≥0) (cum p F) := by
  induction p with
  | zero =>
    simp [cum]
  | succ p ih =>
    have he : cum (p+1) F = fun x => cum p F x + prim (F p) x := by
      ext
      simp [cum, Finset.sum_range_succ]
    rw [he, Nat.cast_succ]
    exact ih.add (hf p).lip

theorem cum_deriv {F : ℕ → ℝ → ℝ} (hf : ∀ i, Profile (F i)) (p : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ y : ℝ, y ∈ Icc 0 b → HasDerivAt (cum p F) (rate p F y) y := by
  filter_upwards [ae_all_iff.mpr (fun i => (hf i).deriv hb)] with y hy
  intro hy'
  exact HasDerivAt.fun_sum (A := fun i => prim (F i)) (A' := fun i => F i y)
    (fun i _ => hy i hy')

/-- An array as it occurs after weak convergence. No reflected
bounds at exceptional times are assumed as inputs. -/
structure Ranks where
  p : ℕ
  k : ℕ
  b : ℝ
  q : ℝ
  A : ℕ → ℝ → ℝ
  B : ℕ → ℝ → ℝ
  X : ℕ → ℝ → ℝ
  m : ℝ → ℝ
  kp : 1 ≤ k
  kmax : k ≤ p
  qlo : (k : ℝ) - 1 < q
  qhi : q ≤ k
  pos : 0 < b
  live : b ∈ used m
  rows : ∀ i, Triad (A i) (B i) m
  spatial : ∀ i, Profile (X i)
  credit : ∀ᵐ y : ℝ, y ∈ Ioo 0 (2*b) → ∀ i < p, m y ≤ B i y
  cap_in : ∀ᵐ y : ℝ, y ∈ Ioo 0 (2*b) → rate p X y ≤ rate p A y
  cap_out : ∀ᵐ y : ℝ, y ∈ Ioo 0 (2*b) → rate p X y + rate p B y ≤ p
  ordered : ∀ᵐ y : ℝ, y ∈ Ioo 0 b → ∀ i j, i ≤ j → j < p → A j y ≤ A i y
  base : ∀ v ∈ Icc 0 b, q * v ≤ cum p A v

namespace Ranks
variable (s : Ranks)

theorem input (i : ℕ) : Profile (s.A i) := (s.rows i).input
theorem output (i : ℕ) : Profile (s.B i) := (s.rows i).output
theorem activity : Profile s.m := (s.rows 0).active

end Ranks
end TerminalDensity
