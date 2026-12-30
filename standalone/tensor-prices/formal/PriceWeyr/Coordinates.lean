module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Additive prices on Weyr coordinates

An object has integer, finitely supported coordinates. The weighted sum of its
coordinates is the dimension. It suffices that each unit coordinate is a
difference of two objects, as for two columns of consecutive lengths.

The bound is imposed only on pairs of equal dimension. We pass to their
formal differences without assuming that the price factors through the
coordinates and without extending the domain to real vectors.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

variable {ι M : Type*}

/-- Pairing with an integer vector. -/
def pair (a : ι → ℝ) : (ι →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun z => (z : ℝ) * a i
      map_zero' := by simp
      map_add' := by intros; simp [add_mul] }

@[simp] theorem pair_single (a : ι → ℝ) (i : ι) (n : ℤ) :
    pair a (Finsupp.single i n) = (n : ℝ) * a i := by
  rw [pair, Finsupp.liftAddHom_apply_single]
  rfl

theorem pair_eq_sum (a : ι → ℝ) (z : ι →₀ ℤ) :
    pair a z = ∑ i ∈ z.support, (z i : ℝ) * a i := by
  rw [pair, Finsupp.liftAddHom_apply]
  rfl

theorem pair_split (p a d : ι → ℝ) (b : ℝ) (h : ∀ i, p i = b * d i + a i)
    (z : ι →₀ ℤ) : pair p z = b * pair d z + pair a z := by
  rw [pair_eq_sum, pair_eq_sum, pair_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]
  ring

/-- The dimension coordinate takes its values in ℕ, considered inside ℝ. -/
def degree (d : ι → ℕ) : ι → ℝ := fun i => d i

/-- The dual bound on the integer kernel. -/
def KernelBound (d : ι → ℕ) (p : ι → ℝ) (C : ℝ) : Prop :=
  ∀ z : ι →₀ ℤ, pair (degree d) z = 0 →
    ∀ R : ℝ, 0 ≤ R → (∀ i, |(z i : ℝ)| ≤ R) → |pair p z| ≤ C * R

variable [AddCommMonoid M]

/-- A family of additive coordinates and the equal-dimension estimate. -/
structure Chart (w : M →+ (ι →₀ ℤ)) (F : M →+ ℝ) (d : ι → ℕ) (C : ℝ) : Prop where
  span (i : ι) : ∃ x y, w x - w y = Finsupp.single i 1
  bound (x y : M) : pair (degree d) (w x) = pair (degree d) (w y) →
    ∀ R : ℝ, 0 ≤ R → (∀ i, |((w x - w y) i : ℝ)| ≤ R) → |F x - F y| ≤ C * R

variable {w : M →+ (ι →₀ ℤ)} {F : M →+ ℝ} {d : ι → ℕ} {C : ℝ}

/-- Every integral test vector is a difference, with both price and
coordinate differences known from the elementary witnesses. -/
theorem differences (p : ι → ℝ)
    (h : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1 ∧ F x - F y = p i)
    (z : ι →₀ ℤ) : ∃ x y, w x - w y = z ∧ F x - F y = pair p z := by
  have hnat (i : ι) (n : ℕ) : ∃ x y,
      w x - w y = Finsupp.single i (n : ℤ) ∧ F x - F y = pair p (Finsupp.single i n) := by
    obtain ⟨x, y, hx, hy⟩ := h i
    refine ⟨n • x, n • y, ?_, ?_⟩
    · rw [map_nsmul, map_nsmul, ← smul_sub, hx, Finsupp.smul_single]
      simp
    · rw [map_nsmul, map_nsmul, ← smul_sub, hy, pair_single]
      simp only [nsmul_eq_mul, Int.cast_natCast]
  have hsingle (i : ι) (n : ℤ) : ∃ x y,
      w x - w y = Finsupp.single i n ∧ F x - F y = pair p (Finsupp.single i n) := by
    cases n with
    | ofNat k => exact hnat i k
    | negSucc k =>
      obtain ⟨x, y, hx, hy⟩ := hnat i (k+1)
      refine ⟨y, x, ?_, ?_⟩
      · rw [← neg_sub, hx, ← Finsupp.single_neg]
        rfl
      · rw [← neg_sub, hy, ← map_neg, ← Finsupp.single_neg]
        rfl
  induction z using Finsupp.induction with
  | zero => exact ⟨0, 0, by simp⟩
  | single_add i k z _ _ ih =>
    obtain ⟨x, y, hx, hy⟩ := ih
    obtain ⟨x', y', hx', hy'⟩ := hsingle i k
    refine ⟨x' + x, y' + y, ?_, ?_⟩
    · rw [map_add, map_add, add_sub_add_comm, hx', hx]
    · rw [map_add, map_add, add_sub_add_comm, hy', hy, map_add]

theorem Chart.coordinates (h : Chart w F d C) :
    ∃ p : ι → ℝ, KernelBound d p C ∧ ∀ x, F x = pair p (w x) := by
  classical
  choose u v huv using h.span
  let p (i : ι) := F (u i) - F (v i)
  have lift := differences (w := w) (F := F) p (fun i => ⟨u i, v i, huv i, rfl⟩)
  refine ⟨p, ?_, ?_⟩
  · intro z hz R hR hc
    obtain ⟨x, y, hw, hp⟩ := lift z
    rw [← hp]
    apply h.bound x y _ R hR
    · rw [hw]
      exact hc
    · rw [← sub_eq_zero, ← map_sub, hw, hz]
  · intro x
    obtain ⟨u', v', hu, hv⟩ := lift (w x)
    have hcoord : w u' = w (v' + x) := by
      rw [map_add, add_comm]
      exact sub_eq_iff_eq_add.mp hu
    have hz := h.bound u' (v' + x) (by rw [hcoord]) 0 le_rfl
      (by intro i; simp [hcoord])
    rw [map_add, mul_zero, abs_nonpos_iff, sub_eq_zero] at hz
    rw [← hv, hz]
    ring

end PhasePrices.Weyr
