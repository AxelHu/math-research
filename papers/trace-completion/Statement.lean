import TraceCompletion

/-! Independent statement checks for selected steps, not the full theorem. -/

namespace TraceCompletionChecks
open TraceCompletion

variable {K : Type*} [Field K]

theorem overlap {I : Type*} [Fintype I] (s : Equiv.Perm I) (c x : I → K)
    (h : ∀ i, x i = c i * x (s i)) (nz : ∀ i, x i ≠ 0) :
    ∏ i, c i = 1 :=
  cyclic_norm s c x h nz

theorem necessary_to_split {d α β R a b c u v w : K}
    (hd : d ≠ 0) (xx : a*u = 0) (yy : b*v = 0) (xy : d = a*v+b*u)
    (x : α = a*w+c*u) (y : β = b*w+c*v) (z : R = c*w) :
    d*R = α*β :=
  product_test hd xx yy xy x y z

theorem field_end (X Z Y W c d : K) (hc : c*d = 1) (hx : X = -d*Y) :
    X*Z+W*Y+c*X*W+d*Y*Z = 0 :=
  field_radical X Z Y W c d hc hx

theorem twisted_end (θ : K ≃+* K) {c ν a b d e f g : K}
    (hc : c ≠ 0) (hn : ν ≠ 0) (hnc : ν ≠ c)
    (H : Residual θ c ν a b d e f g)
    (X Z Y W X' Z' Y' W' : K)
    (hx : X = -f*Y) (hx' : X' = -θ f*Y') :
    X*Z'-c*X'*Z+W*Y'-c*W'*Y+a*X*W+b*(X*W'+X'*W)+d*X'*W'
      +e*Y*Z+f*(Y*Z'+Y'*Z)+g*Y'*Z' = 0 :=
  twisted_radical θ hc hn hnc H X Z Y W X' Z' Y' W' hx hx'

theorem transposed_support {p : ℕ} [Fact p.Prime] (π : ZMod p → ZMod p)
    {s t ε : ZMod p} (he : ε ≠ 0) (hst : s ≠ t)
    (hs : ∀ i, π (i+s) = π i + ε*t) (ht : ∀ i, π (i+t) = π i + ε*s) :
    s = -t := TraceCompletion.transpose π he hst hs ht

theorem finish {V M L : Type*} [AddCommGroup V] [AddCommGroup M] [Zero L]
    [Fintype V] [Fintype M] (h : Fintype.card M < Fintype.card V)
    (A : V → V → M) (B : V → V → L)
    (ha : ∀ x y z, A x (y-z) = A x y - A x z)
    (r : V) (hr : r ≠ 0) (rad : ∀ x, B r x = 0) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ A x y = 0 ∧ B x y = 0 :=
  radical_kernel h A B ha r hr rad

end TraceCompletionChecks
