module

public import OrderedDefect.Carry
public import OrderedDefect.Polarization

@[expose] public section

/-!
# The square-divisor obstruction

For any family of columns recovering fᵢ and gᵢ+aτ, with τ the sum of
the fᵢ, every freely cancelling word has integral τ-weight divisible
by p². No independence, uniformity, or injectivity of the rows is needed.
-/

namespace OrderedPhases.Defect

open Finset

variable {p : ℕ} [Fact p.Prime] {X D : Type*}

/-- Integer digit weight = final low digit + p times the net carry. -/
lemma signed_digits (τ : X → ZMod p) (w : Word X) :
    signed (fun x => ((τ x).val : ℤ)) w =
      ((signed τ w).val : ℤ) + (p : ℤ) * walk τ (fun x => carry (τ x)) w := by
  induction w with
  | nil => simp [signed, walk]
  | cons a w ih =>
    let z := signed τ w - τ a.2
    have hx := digit_add (τ a.1) z
    have hy := digit_add (τ a.2) z
    rw [show τ a.1 + z = signed τ (a::w) by rw [signed_cons]; unfold z; ring] at hx
    rw [show τ a.2 + z = signed τ w by unfold z; ring] at hy
    rw [signed_cons, ih, walk]
    change _ = _ + (p : ℤ) * (carry (τ a.1) z - carry (τ a.2) z +
      walk τ (fun x => carry (τ x)) w)
    rw [mul_add, mul_sub]
    omega

/-- Vanishing of the low digit and the carry forces two factors of p. -/
lemma square_of_carry (τ : X → ZMod p) (w : Word X)
    (hs : signed τ w = 0)
    (hw : walk τ (fun x z => (carry (τ x) z : ZMod p)) w = 0) :
    (p : ℤ)^2 ∣ signed (fun x => ((τ x).val : ℤ)) w := by
  have h : (p : ℤ) ∣ walk τ (fun x => carry (τ x)) w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    exact (walk_map (Int.castRingHom (ZMod p)).toAddMonoidHom τ
      (fun x => carry (τ x)) w).symm.trans hw
  rw [signed_digits, hs, ZMod.val_zero, Nat.cast_zero, zero_add, sq]
  exact mul_dvd_mul (dvd_refl _) h

/-- The argument works for any finite number of summands. -/
theorem obstruction_signed {I : Type*} [Fintype I]
    (f g : I → X → ZMod p) (τ : X → ZMod p) (L : (I × ZMod p) → X → D)
    (hs : ∀ x, τ x = ∑ i, f i x)
    (hf : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = f i x)
    (hg : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = g i x + a * τ x)
    (w : Word X) (hc : Cancels L w) :
    (p : ℤ)^2 ∣ signed (fun x => ((τ x).val : ℤ)) w := by
  apply square_of_carry τ w
  · rw [funext hs, signed_sum]
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨u, hu⟩ := hf i 0
    simpa only [hu] using hc.zero (i,0) u
  · have e (x : X) (z : ZMod p) :
        (carry (τ x) z : ZMod p) = ∑ i, f i x * kernel 1 (τ x) z := by
      rw [carry_kernel, ← sum_mul, ← hs]
    simp only [e, walk_sum]
    refine sum_eq_zero fun i _ => ?_
    exact test_vanishes hc (f i) (g i) τ (fun a => (i,a)) (hf i) (hg i)

/-- Three sources suffice for the explicit rank-two counterexample. -/
theorem obstruction [Fintype X] [DecidableEq X]
    (f g : Fin 3 → X → ZMod p) (τ : X → ZMod p) (L : (Fin 3 × ZMod p) → X → D)
    (hs : ∀ x, τ x = ∑ i, f i x)
    (hf : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = f i x)
    (hg : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = g i x + a * τ x)
    (w : Word X) (hc : Cancels L w) :
    (p : ℤ)^2 ∣ ∑ x, count w x * ((τ x).val : ℤ) := by
  have h := obstruction_signed f g τ L hs hf hg w hc
  rw [← eval_count, eval_apply] at h
  simpa only [zsmul_eq_mul, Int.cast_id] using h

end OrderedPhases.Defect
