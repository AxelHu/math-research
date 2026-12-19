import TraceCompletion.CoordinateWidth
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic steps in the trace-hyperplane completion obstruction.
The geometric arguments are in the paper. -/

namespace TraceCompletion
variable {K : Type*} [Field K]

/-- The comparison of an overlapping chain implies a norm identity. -/
theorem cyclic_norm {I : Type*} [Fintype I] (s : Equiv.Perm I) (c x : I → K)
    (h : ∀ i, x i = c i * x (s i)) (nz : ∀ i, x i ≠ 0) :
    ∏ i, c i = 1 := by
  apply mul_right_cancel₀ (show ∏ i, x i ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
  rw [one_mul]
  conv_rhs => rw [show x = fun i => c i * x (s i) from funext h]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp s x]

/-- Factoring the tangent quadratic forces dR = αβ.
The six hypotheses record the coefficients of x²,y²,xy,x,y,1. -/
theorem product_test {d α β R a b c u v w : K}
    (hd : d ≠ 0) (xx : a*u = 0) (yy : b*v = 0) (xy : d = a*v+b*u)
    (x : α = a*w+c*u) (y : β = b*w+c*v) (z : R = c*w) :
    d*R = α*β := by
  have hab : a*b = 0 := by
    apply mul_left_cancel₀ hd
    rw [xy]
    linear_combination a^2*yy+b^2*xx
  have huv : u*v = 0 := by
    apply mul_left_cancel₀ hd
    rw [xy]
    linear_combination v^2*xx+u^2*yy
  rw [xy, x, y, z]
  linear_combination -(w^2)*hab - c^2*huv

theorem field_polar (X Z Y W c d : K) :
    X*Z+W*Y+c*X*W+d*Y*Z =
      (X+d*Y)*(Z+c*W)+(1-c*d)*W*Y := by ring

theorem field_radical (X Z Y W c d : K) (hc : c*d = 1) (hx : X = -d*Y) :
    X*Z+W*Y+c*X*W+d*Y*Z = 0 := by rw [field_polar, hc, hx]; ring


/-- Row zero after solving the two adjacent equations.
The four arguments belonging to the neighbouring rows are u,v and U,V. -/
def Residual (θ : K ≃+* K) (c ν a b d e f g : K) : Prop :=
  ∀ u v x y z w U V : K,
    let P := -θ.symm a*u - θ.symm b*x - (θ.symm e*v+θ.symm f*y)*(θ.symm c)⁻¹
    let R := (θ b*z+θ d*U)*(θ c)⁻¹ + ν*(θ f*w+θ g*V)
    let E := e*y+f*w
    let J := f*y+g*w
    let A := a*x+b*z+E
    let B := b*x+d*z+ν*J
    (ν-c)*(x*w-c*z*y+E*P+J*R) = (R+A)*(B-c*P)

/-- The initial quadratic really has the shape used in the factor test.
Here x,z are the two independent missing X coordinates; a₁,b₁ are
the C-row contributions, E,J the D-row coefficients. -/
theorem initial (x z c ν P R a₁ b₁ E J residual : K) :
    x*(ν*z+R)-c*z*(x+P)+a₁*x+b₁*z+E*(x+P)+J*(ν*z+R)+residual =
      (ν-c)*x*z+(R+(a₁+E))*x+((b₁+ν*J)-c*P)*z+(residual+E*P+J*R) := by ring

set_option maxHeartbeats 800000 in
theorem diagonal (θ : K ≃+* K) {c ν a b d e f g : K}
    (hc : c ≠ 0) (hn : ν ≠ 0) (H : Residual θ c ν a b d e f g) :
    a = 0 ∧ d = 0 ∧ e = 0 ∧ g = 0 := by
  have hp := inv_ne_zero (θ.map_ne_zero_iff.mpr hc)
  have hm := inv_ne_zero (θ.symm.map_ne_zero_iff.mpr hc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t : c*a*θ.symm a = 0 := by
      have t₁ := H 1 0 1 0 0 0 0 0
      have t₀ := H 0 0 1 0 0 0 0 0
      dsimp only at t₁ t₀
      linear_combination t₀ - t₁
    by_contra nz
    exact mul_ne_zero (mul_ne_zero hc nz) (θ.symm.map_ne_zero_iff.mpr nz) t
  · have t : d*θ d*(θ c)⁻¹ = 0 := by
      have t₁ := H 0 0 0 0 1 0 1 0
      have t₀ := H 0 0 0 0 1 0 0 0
      dsimp only at t₁ t₀
      linear_combination t₀ - t₁
    by_contra nz
    exact mul_ne_zero (mul_ne_zero nz (θ.map_ne_zero_iff.mpr nz)) hp t
  · have t : ν*e*θ.symm e*(θ.symm c)⁻¹ = 0 := by
      have t₁ := H 0 1 0 1 0 0 0 0
      have t₀ := H 0 0 0 1 0 0 0 0
      dsimp only at t₁ t₀
      linear_combination t₀ - t₁
    by_contra nz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn nz)
      (θ.symm.map_ne_zero_iff.mpr nz)) hm t
  · have t : c*ν*g*θ g = 0 := by
      have t₁ := H 0 0 0 0 0 1 0 1
      have t₀ := H 0 0 0 0 0 1 0 0
      dsimp only at t₁ t₀
      linear_combination t₀ - t₁
    by_contra nz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hn) nz) (θ.map_ne_zero_iff.mpr nz) t


/- The two off-diagonal comparisons and their conjugates. -/
set_option maxHeartbeats 800000 in
theorem offdiag (θ : K ≃+* K) {c ν b f : K}
    (hc : c ≠ 0) (hnc : ν ≠ c) (H : Residual θ c ν 0 b 0 0 f 0) :
    b*f = -c ∧ b*θ f = 1 := by
  have eq : (θ b*(θ c)⁻¹+b)*(b+c*θ.symm b) = 0 := by
    have ht := H 0 0 1 0 1 0 0 0
    dsimp only [map_zero] at ht
    linear_combination -ht
  have he : b+c*θ.symm b = 0 := by
    rcases mul_eq_zero.mp eq with h|h
    · apply θ.injective
      have k := mul_inv_cancel₀ (θ.map_ne_zero_iff.mpr hc)
      rw [map_add, map_mul, RingEquiv.apply_symm_apply, map_zero]
      linear_combination θ c*h - θ b*k
    · exact h
  have hf : f*θ.symm b = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hnc)
    have ht := H 0 0 1 0 0 1 0 0
    dsimp only [map_zero] at ht
    linear_combination -ht - (ν*θ f+f)*he
  constructor
  · linear_combination f*he - c*hf
  · have h := congrArg θ hf
    rw [map_mul, RingEquiv.apply_symm_apply, map_one, mul_comm] at h
    exact h

/-- Expansion of the cyclic product; indices without and with a prime
stand for 0 and 1. -/
theorem twisted_polar (X Z Y W X' Z' Y' W' c b f f' : K)
    (hc : b*f = -c) (hu : b*f' = 1) :
    X*Z'-c*X'*Z+W*Y'-c*W'*Y+b*(X*W'+X'*W)+f*(Y*Z'+Y'*Z) =
      b*((X+f*Y)*(W'+f'*Z')+(W+f*Z)*(X'+f'*Y')) := by
  linear_combination -(X'*Z+W'*Y)*hc - (X*Z'+W*Y'+f*(Y*Z'+Y'*Z))*hu

set_option maxHeartbeats 800000 in
theorem twisted_radical (θ : K ≃+* K) {c ν a b d e f g : K}
    (hc : c ≠ 0) (hn : ν ≠ 0) (hnc : ν ≠ c)
    (H : Residual θ c ν a b d e f g)
    (X Z Y W X' Z' Y' W' : K)
    (hx : X = -f*Y) (hx' : X' = -θ f*Y') :
    X*Z'-c*X'*Z+W*Y'-c*W'*Y+a*X*W+b*(X*W'+X'*W)+d*X'*W'
      +e*Y*Z+f*(Y*Z'+Y'*Z)+g*Y'*Z' = 0 := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagonal θ hc hn H
  obtain ⟨hb,hb'⟩ := offdiag θ hc hnc H
  simp only [zero_mul, add_zero]
  rw [twisted_polar _ _ _ _ _ _ _ _ _ _ _ _ hb hb', hx, hx']
  ring

/-- Any fixed shift rule on a prime cycle determines all its multiples. -/
theorem iter_shift {p : ℕ} [Fact p.Prime] (π : ZMod p → ZMod p)
    {s a : ZMod p} (h : ∀ i, π (i+s) = π i + a) (t : ZMod p) :
    π (t*s) = π 0 + t*a := by
  have ht (n : ℕ) : π ((n : ZMod p)*s) = π 0 + n*a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, h, ih]
      ring
  simpa using ht t.val

theorem transpose {p : ℕ} [Fact p.Prime] (π : ZMod p → ZMod p)
    {s t ε : ZMod p} (he : ε ≠ 0) (hst : s ≠ t)
    (hs : ∀ i, π (i+s) = π i + ε*t) (ht : ∀ i, π (i+t) = π i + ε*s) :
    s = -t := by
  have a := iter_shift π hs t
  have b := iter_shift π ht s
  rw [mul_comm t s] at a
  have h : ε*((s-t)*(s+t)) = 0 := by linear_combination a-b
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left he)).resolve_left
    (sub_ne_zero.mpr hst))


/-- A common radical for the corrected second component forces singularity
of the pair, as soon as the first component has a smaller target. -/
theorem radical_kernel {V M L : Type*} [AddCommGroup V] [AddCommGroup M] [Zero L]
    [Fintype V] [Fintype M] (h : Fintype.card M < Fintype.card V)
    (A : V → V → M) (B : V → V → L)
    (ha : ∀ x y z, A x (y-z) = A x y - A x z)
    (r : V) (hr : r ≠ 0) (rad : ∀ x, B r x = 0) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ A x y = 0 ∧ B x y = 0 := by
  by_contra bad
  have hi : Function.Injective (A r) := by
    intro y z heq
    by_contra hn
    exact bad ⟨r, y-z, hr, sub_ne_zero.mpr hn, by rw [ha, heq, sub_self], rad _⟩
  exact (not_le_of_gt h) (Fintype.card_le_of_injective _ hi)

/-- A vanishing polarization gives a nontrivial collision on the full graph,
including the possibility of a repeated summand. -/
theorem graph_obstruction {V E : Type*} [AddCommGroup V] [AddCommGroup E]
    (Q : V → E) (x y : V) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Q (x+y)-Q x-Q y+Q 0 = 0) :
    (x, Q x) + (y, Q y) = (x+y, Q (x+y)) + (0, Q 0) ∧
    (x, Q x) ≠ (0, Q 0) ∧ (y, Q y) ≠ (0, Q 0) := by
  refine ⟨Prod.ext (by simp) ?_, fun e => hx (congrArg Prod.fst e),
    fun e => hy (congrArg Prod.fst e)⟩
  change Q x + Q y = Q (x+y) + Q 0
  rw [sub_sub] at h
  rw [sub_add_eq_add_sub] at h
  exact (sub_eq_zero.mp h).symm

end TraceCompletion
