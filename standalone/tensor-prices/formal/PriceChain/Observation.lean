module
public import PriceChain.Trace
public import PriceChain.Odd

@[expose] public section

/-!
# From biadditive trace data to the pencil bounds

The alphabets and change of basis are K-linear, while the auxiliary
observations are merely additive in each argument and take values in
the subfield k. Scalar extraction is done internally on both sides.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K k E X Y : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field k] [Fintype k] [Algebra k K]
    [AddCommGroup E] [Module K E] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]

def observed (A : Form K E) (c : Bi k X) (x y : E × X) :=
  Algebra.trace k K (A x.1 y.1) + c x.2 y.2

lemma extract_observed (A : Form K E) (c : Bi k X) (x y : E × X) :
    ∑ a : Kˣ, (a : K)⁻¹ * ∑ b : Kˣ, (b : K)⁻¹ *
      algebraMap k K (observed A c ((a : K) • x) ((b : K) • y)) =
        block A (component K c) x y := by
  have h (a b : Kˣ) :
      observed A c ((a : K) • x) ((b : K) • y) =
        traced k A ((a : K) • x.1) ((b : K) • y.1) +
          c ((a : K) • x.2) ((b : K) • y.2) := rfl
  simp only [h,map_add,mul_add,sum_add_distrib]
  rw [← component_apply, ← component_apply, recover_trace,block_apply]

lemma change_observed {A B : Form K E} {c : Bi k X} {d : Bi k Y}
    (e : (E × X) ≃ₗ[K] (E × Y))
    (he : ∀ x y, observed B d (e x) (e y) = observed A c x y)
    (x y : E × X) :
    block B (component K d) (e x) (e y) = block A (component K c) x y := by
  rw [← extract_observed,← extract_observed]
  simp only [← map_smul e,he]

def TraceMatch (A B : Series K E) (c d : Bi k X) (g h : Bi k Y) : Prop :=
  ∃ e : (E × X) ≃ₗ[K] (E × Y),
    (∀ x y, observed (B 0) g (e x) (e y) = observed (A 0) c x y) ∧
    (∀ x y, observed (B 1) h (e x) (e y) = observed (A 1) d x y)

variable {A B : Series K E} {c d : Bi k X} {g h : Bi k Y} {n : ℕ}

theorem TraceMatch.lift (he : TraceMatch A B c d g h) :
    Congruent (block (A 0) (component K c)) (block (A 1) (component K d))
      (block (B 0) (component K g)) (block (B 1) (component K h)) := by
  obtain ⟨e,h₁,h₂⟩ := he
  exact ⟨e,change_observed e h₁,change_observed e h₂⟩

variable [FiniteDimensional K X] [FiniteDimensional K Y]

theorem trace_fixed [CharP K 2] (he : TraceMatch (base K n) (twist K n) c d c d) :
    n * (n-1) / 2 ≤ finrank K X :=
  pencil_fixed he.lift

theorem trace_moving [CharP K 2] (he : TraceMatch (base K n) (twist K n) c d g h) :
    n-1 ≤ finrank K X ∧ n-1 ≤ finrank K Y :=
  pencil_different he.lift

theorem trace_nonsquare_fixed {ν : K} (hn : 0 < n) (hv : ¬ IsSquare ν) :
    ¬ TraceMatch (base K n) (ν • base K n) c d c d :=
  fun he => nonsquare_fixed (C := component K c) (D := component K d) hn hv he.lift

theorem trace_nonsquare_moving {ν : K} (hn : 0 < n) (hv : ¬ IsSquare ν)
    (he : TraceMatch (base K n) (ν • base K n) c d g h) :
    n ≤ finrank K X ∧ n ≤ finrank K Y :=
  nonsquare_different (C := component K c) (D := component K d)
    (G := component K g) (H := component K h) hn hv he.lift

end
end PhasePrices.Chain
