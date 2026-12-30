module
public import PriceTransfer.Level

@[expose] public section

/-!
# Global theorem for arbitrary finite abelian slot groups

The two physical coordinates are additive isomorphisms. Once the
common quotient maps and information sets are given, every mask is
constructed by duality. In particular there is no analytic or slice
hypothesis. The final exponent uses d bits per slot letter.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {X W : Type*} [AddCommGroup X] [Fintype X]
    [AddCommGroup W] [Fintype W] [DecidableEq (Dual W)]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    {I : ι → Type} [∀ j, LinearOrder (I j)] [∀ j, Fintype (I j)]
    {R T : ι → Type*} {G : ι → Type}
    [∀ j, AddCommGroup (R j)] [∀ j, Fintype (R j)]
    [∀ j, AddCommGroup (T j)] [∀ j, Fintype (T j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]
    {x : X ≃+ (∀ j, (I j → W) × R j)} {y : X ≃+ (∀ j, (I j → W) × T j)}
    (P : Projections (pull x) (pull y) G) (C : ∀ j, Code (P.p j) (P.q j))

def translations (j : ι) (s : I j → Bool) :
    MaskSpace (C j).π s →+ X := maskMap (C j).π (P.left j) s

include P C in
omit [∀ j, Fintype (G j)] [Fintype ι] in
lemma earlier_fixed (i j : ι) (h : j < i) (s : I i → Bool)
    (t : MaskSpace (C i).π s) :
    x (translations P C i s t) j = 0 ∧ y (translations P C i s t) j = 0 := by
  have he (a : Dual ((I j → W) × R j)) (b : Dual ((I j → W) × T j)) : a (x (translations P C i s t) j) * b (y (translations P C i s t) j) = 1 := by
    change (pull x j a + pull y j b) (maskMap (C i).π (P.left i) s t) = 1
    rw [eval_maskMap, (P.earlier i j h a b).1, map_zero, AddChar.map_zero_eq_one]
  constructor
  · apply AddChar.forall_apply_eq_zero.mp
    intro a
    simpa using he a 0
  · apply AddChar.forall_apply_eq_zero.mp
    intro b
    simpa using he 0 b

def penaltyExponent {J : Type*} [Fintype J] (a b : J → W → ℂ)
    (K : ℕ) (ε : ℝ) :=
  (2 * (K : ℝ) * (2 * ε) ^ 2 - costRate * ∑ i, deficit (a i) (b i)) / 2

include P C in
omit [Fintype ι] in
lemma level_bound (j : ι) [∀ u, Fintype (MaskSpace (C j).π u)]
    (a b : I j → W → ℂ) (r : R j → ℂ) (s : T j → ℂ)
    (hr : ∀ z, ‖r z‖ ≤ 1) (hs : ∀ z, ‖s z‖ ≤ 1)
    {ε : ℝ} (he : 2 * (2 * ε) ≤ 1)
    (ha : ∀ i, Close (a i) ε) (hb : ∀ i, Close (b i) ε)
    {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d) (z : X) :
    ∑ u, maskMass u * ‖slice (translations P C j u)
      (fun t => slotValue a b r s (x t j) (y t j)) z‖ ^ 2 ≤
        Real.exp (penaltyExponent a b (d * (C j).A.card) ε) ^ 2 := by
  rw [penaltyExponent, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le]
  refine slice_decay _ _ _ (fun i => deficit (a i) (b i))
    (fun i => (deficit_bounds (ha i) (hb i)).1)
    (fun i => (deficit_bounds (ha i) (hb i)).2.1) _ ?_
  intro u
  let L := ((Pi.evalAddMonoidHom _ j).comp x.toAddMonoidHom).comp (translations P C j u)
  let M := ((Pi.evalAddMonoidHom _ j).comp y.toAddMonoidHom).comp (translations P C j u)
  have hl : Acts (C j).π u L := by
    intro α β t
    change pull x j (puncturedDual (α,β)) (maskMap (C j).π (P.left j) u t) = _
    rw [eval_maskMap, show P.left j (pull x j (puncturedDual (α,β))) = (C j).π α from
      (C j).first α β]
  have hm : Acts (C j).π u M := by
    intro α β t
    change pull y j (puncturedDual (α,β)) (maskMap (C j).π (P.left j) u t) = _
    rw [eval_maskMap, show P.left j (pull y j (puncturedDual (α,β))) = (C j).π α from
      (C j).second α β]
  simp only [slice, map_add, Pi.add_apply]
  exact canonical_fibre (C := C j) hl hm a b r s hr hs ha hb he hd (x z j) (y z j)

include P C in
/-- Explicit arbitrary-scale comparison. The quotient extensions on
character groups, the retained slots and their information sets are
the only geometric inputs. The residual functions may be arbitrary
bounded joint functions of all discarded slots on their respective
sides. A last level with no retained slots is allowed. -/
theorem canonical_transfer
    (a b : ∀ j, I j → W → ℂ) (r : ∀ j, R j → ℂ) (s : ∀ j, T j → ℂ)
    (hr : ∀ j z, ‖r j z‖ ≤ 1) (hs : ∀ j z, ‖s j z‖ ≤ 1)
    (ε : ι → ℝ) (h0 : ∀ j, 0 ≤ ε j)
    (h1 : ∀ j, Real.exp 1 * (2 * ε j) ≤ 1)
    (ha : ∀ j i, Close (a j i) (ε j)) (hb : ∀ j i, Close (b j i) (ε j))
    {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d) :
    ‖𝔼 t, ∏ j, punctured (a j) (r j) (x t j) * punctured (b j) (s j) (y t j)‖ ≤
      Real.exp (∑ j, ((2 * d + 2 * Real.exp 1 ^ 2 * (Fintype.card W : ℝ)) *
          (C j).A.card * ε j ^ 2 - costRate / 4 * ∑ i, deficit (a j i) (b j i))) := by
  classical
  let F (j : ι) (t : X) := slotValue (a j) (b j) (r j) (s j) (x t j) (y t j)
  have he (j) : 2 * (2 * ε j) ≤ 1 := by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    exact (mul_le_mul_of_nonneg_right h2 (mul_nonneg (by norm_num) (h0 j))).trans (h1 j)
  let L j := Real.exp (penaltyExponent (a j) (b j) (d * (C j).A.card) (ε j))
  let U j := Real.exp ((C j).upper (ε j))
  let _ : ∀ j u, Fintype (MaskSpace (C j).π u) := fun _ _ => Fintype.ofFinite _
  let mask : SliceBound F (P.profile (fun j => (C j).d)) L :=
    { Index := fun j => I j → Bool
      Space := fun j => MaskSpace (C j).π
      u := translations P C
      p := fun _ => maskMass
      older := by
        intro i j hj m z t
        obtain ⟨hx, hy⟩ := earlier_fixed P C i j hj m z
        simp only [F, map_add, Pi.add_apply, hx, hy, add_zero]
      coverage := fun j ψ => (C j).coverage (P.left j) ψ
      bound := fun j => level_bound P C j (a j) (b j) (r j) (s j)
        (hr j) (hs j) (he j) (ha j) (hb j) hd }
  refine (physical x y P (fun j => punctured (a j) (r j)) (fun j => punctured (b j) (s j))
    (fun j => (C j).d) U L (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)
    (fun j => (C j).estimate _ _ _ _ (hr j) (hs j) (h0 j) (h1 j) (ha j) (hb j))
    mask).trans ?_
  unfold U L
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_half, ← Real.exp_half, ← Real.exp_add,
    Real.exp_le_exp, sum_div, sum_div, ← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  unfold Code.upper penaltyExponent
  rw [Nat.cast_mul]
  ring

end
end PhasePrices.Transfer
