module
public import PriceMixed.Expect

@[expose] public section

/-!
# A box estimate with two translation families

The two translations may live on different finite groups.  An input
factor invariant under either family can be removed.  On a product of
slots this applies to every one-slot factor when the two supports are
disjoint, without requiring the input functions to have unit modulus.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X U V : Type*} [AddCommGroup X] [AddCommGroup U] [AddCommGroup V]

/-- Mixed second difference. -/
def box (f : X → ℂ) (r t : X) : X → ℂ := diff t (diff r f)

theorem box_cs [Fintype X] [Fintype U] [Fintype V]
    (p : U →+ X) (q : V →+ X) {f g : X → ℂ}
    (hf : Disk f) (hg : Disk g)
    (hp : ∀ x u, f (x + p u) = f x) (hq : ∀ x v, g (x + q v) = g x)
    (H : X → ℂ) :
    ‖𝔼 x, (f x * g x) * H x‖ ^ 4 ≤
      𝔼 u, 𝔼 v, ‖𝔼 x, box H (p u) (q v) x‖ := by
  simp only [mul_assoc]
  let K := fun x => g x * H x
  have h₁ := (shift_bound p hf hp K).trans (Complex.re_le_norm _)
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  refine (norm_mean_sq _).trans (expect_le_expect fun u _ => ?_)
  have hstable (x : X) (v : V) : diff (p u) g (x + q v) = diff (p u) g x := by
    rw [diff, add_right_comm x (q v), hq, hq]
    rfl
  unfold K
  rw [diff_mul]
  refine (shift_bound q (hg.diff (p u)) hstable (diff (p u) H)).trans ?_
  exact (Complex.re_le_norm _).trans (norm_mean_le _)

variable {I W : Type*} [AddCommGroup W]

/-- Coordinate disjointness. Both translation families may be zero on
a coordinate outside the selected columns. -/
def Separate (p : U →+ (I → W)) (q : V →+ (I → W)) : Prop :=
  ∀ i, (∀ u, p u i = 0) ∨ (∀ v, q v i = 0)

variable [Fintype I]

/-- The product of the one-slot factors. -/
def pack (f : I → W → ℂ) (x : I → W) : ℂ := ∏ i, f i (x i)

omit [AddCommGroup W] in
theorem pack_disk {f : I → W → ℂ} (hf : ∀ i, Disk (f i)) : Disk (pack f) := by
  intro x
  rw [pack, norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hf i _)

theorem separate_box [DecidableEq I] [Fintype W] [Fintype U] [Fintype V]
    {p : U →+ (I → W)} {q : V →+ (I → W)} (hs : Separate p q)
    {f : I → W → ℂ} (hf : ∀ i, Disk (f i)) (H : (I → W) → ℂ) :
    ‖𝔼 x, pack f x * H x‖ ^ 4 ≤
      𝔼 u, 𝔼 v, ‖𝔼 x, box H (p u) (q v) x‖ := by
  classical
  let S (i : I) := ∀ u, p u i = 0
  let f₀ := fun i w => if S i then f i w else 1
  let f₁ := fun i w => if S i then 1 else f i w
  have h₀ (i : I) : Disk (f₀ i) := by
    intro w
    by_cases hi : S i
    · simpa only [f₀, ite_eq_left hi] using hf i w
    · simp [f₀, hi]
  have h₁ (i : I) : Disk (f₁ i) := by
    intro w
    by_cases hi : S i
    · simp [f₁, hi]
    · simpa only [f₁, ite_eq_right hi] using hf i w
  have hp (x : I → W) (u : U) : pack f₀ (x + p u) = pack f₀ x := by
    apply prod_congr rfl
    intro i _
    by_cases hi : S i
    · simp only [Pi.add_apply, hi u, add_zero]
    · simp [f₀, hi]
  have hq (x : I → W) (v : V) : pack f₁ (x + q v) = pack f₁ x := by
    apply prod_congr rfl
    intro i _
    by_cases hi : S i
    · simp [f₁, hi]
    · simp only [Pi.add_apply, (hs i).resolve_left hi v, add_zero]
  have he (x : I → W) : pack f x = pack f₀ x * pack f₁ x := by
    unfold pack
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : S i <;> simp [f₀, f₁, hi]
  simp_rw [he]
  exact box_cs p q (pack_disk h₀) (pack_disk h₁) hp hq H

end
end PhasePrices.Mixed
