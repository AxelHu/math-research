module

public import NormDual.Extension

/-! Buying formal inputs while prescribing exact values only on targets. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace OneSided

variable {T : Type*} [CommMonoid T] {S : Model T}

variable {A : Type*} [CommMonoid A] {v : A →* T} {a : A → ℝ}
variable {M : Submonoid T} {w : M → ℝ} {L : M → T → ℝ}

/-- Formal lists need not have distinct realizations in the tensor monoid. -/
def withInputs (S : Model T) (v : A →* T) (a : A → ℝ) : Model T where
  step x y := S.step x y ∨ ∃ i : A, y = S.scale (-a i) (x * v i)
  sum := S.sum
  scale := S.scale
  lower := S.lower
  step_mul t _ _ h := by
    rcases h with h|⟨i,rfl⟩
    · exact Or.inl (S.step_mul t h)
    · exact Or.inr ⟨i,by rw [mul_assoc,S.scale_mul _ t]⟩
  sum_mul := S.sum_mul
  scale_mul := S.scale_mul
  project x := Or.inl (S.project x)

/-- All circuits from a target times arbitrary inputs to a target satisfy
the upper price inequality. -/
def Comparison (v : A →* T) (a : A → ℝ) (w : M → ℝ) (L : M → T → ℝ) : Prop :=
  ∀ (u y : M) (i : A), L u (v i * y) ≤ exp (a i + w y - w u)

def test (v : A →* T) (a : A → ℝ) (L : M → T → ℝ) (u : M) (x : T) (i : A) :=
  exp (-a i) * L u (v i * x)

def best (v : A →* T) (a : A → ℝ) (L : M → T → ℝ) (u : M) (x : T) :=
  ⨆ i, test v a L u x i

theorem Comparison.refBound (hc : Comparison v a w L) (u y : M) (i : A) :
    test v a L u y i ≤ exp (w y - w u) := by
  apply (mul_le_mul_of_nonneg_left (hc u y i) (exp_pos (-a i)).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem Comparison.finite (hc : Comparison v a w L) (hs : AtomSupport S M L)
    {x : T} (h : UnitExpansion S x) (u : M) :
    BddAbove (range (test v a L u x)) := by
  induction h with
  | term hp r =>
    refine ⟨exp r * exp (w 1 - w u), forall_mem_range.mpr fun i => ?_⟩
    unfold test
    rw [← S.scale_mul,hs.scale,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (hs.mono u (S.step_mul (v i) hp))
      (exp_pos _).le).trans (hc.refBound u 1 i)
  | sum he _ _ ih ik =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc'⟩ := ik
    refine ⟨b+c,forall_mem_range.mpr fun i => ?_⟩
    have ht := mul_le_mul_of_nonneg_left (hs.tri u (S.sum_mul (v i) he)) (exp_pos (-a i)).le
    rw [mul_add] at ht
    exact ht.trans (add_le_add (hb (mem_range_self i)) (hc' (mem_range_self i)))

end OneSided
end PhasePrices
