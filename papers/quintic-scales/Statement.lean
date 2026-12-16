import QuinticScales

/-! Independent statement checks. These are checkpoints, not a Lean
construction of the residual planes or a formalization of the geometric
theorem. In the last three statements R is three times the local charge. -/
namespace TwoScalesChecks
open QuinticScales Polynomial

theorem binomial (n r : ℕ) (h : ¬2^r ∣ n) :
    ∃ j, j < 2^r ∧ 0 < j ∧ Nat.choose n j ≡ 1 [MOD 2] :=
  binomial_cutoff n r h

theorem kernel {k I : Type*} [Field k] (x y : k) (A C : I → k × k)
    (rk : ∀ i, det (A i) (C i) = 0)
    (sums : ∀ i j, det (A i+A j) (C i+C j) = 0)
    {s t : I} (ind : det (comb x y A C s) (comb x y A C t) ≠ 0) :
    ∃ r u : k, x*r+y*u=1 ∧ ∀ i,
      A i = times r (comb x y A C i) ∧ C i = times u (comb x y A C i) :=
  common_kernel x y A C rk sums ind

theorem comparison {k : Type*} [Field k] (γ δ J I cY cZ aY aZ U : k[X])
    (cop : IsCoprime γ δ) (nz : δ ≠ 0)
    (hc : γ^4*cY+δ^4*cZ = I*U)
    (ha : γ^4*aY+δ^4*aZ = J^2*U)
    (hcdeg : 2*J.natDegree+cY.natDegree < 4*δ.natDegree)
    (hadeg : I.natDegree+aY.natDegree < 4*δ.natDegree) :
    J^2*cY=I*aY ∧ J^2*cZ=I*aZ :=
  align γ δ J I cY cZ aY aZ U cop nz hc ha hcdeg hadeg

theorem paired_orders (n w R h j k κ f e G V Φ : ℤ)
    (hk : 0 ≤ 2*k+κ) (hk' : 0 ≤ κ) (hj : 0 ≤ j)
    (hn : n=h-2*k-κ) (hw : w=h-j) (hr : R=3*n+w) (he : e=f+h-k)
    (lJ : 4*e ≤ 2*κ+2*h+min (8*G) (2*V))
    (lI : 4*e ≤ 2*κ+2*j+min (8*G) (2*V))
    (pI : 4*e ≤ 2*κ+j+Φ) :
    n+f ≤ e ∧ n+max 0 w+2*f ≤ 4*G ∧ n+max 0 w+2*f ≤ V ∧
    R+4*f+2*k+κ ≤ Φ ∧ w ≤ n+2*k+κ ∧
    (3*e < R+3*f → 0 < n ∧ 0 < w ∧ k+2*κ < n ∧ e ≤ n+w+f) :=
  common_orders n w R h j k κ f e G V Φ hk hk' hj hn hw hr he lJ lI pI

variable {I : Type*} [Fintype I]

theorem no_missing {H d y g a b D c : ℤ} (R C Y : I → ℤ)
    (hD : 0 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hd : H = 5*d-4*y-g)
    (orders : ∀ i, 2*R i ≤ 3*C i+12*Y i)
    (sr : ∑ i, R i = 6*(c+d-g+a)-3*D+2*(b-a))
    (sc : ∑ i, C i = 4*c)
    (sy : ∑ i, Y i = 4*y) : H ≤ 4*d+D :=
  full R C Y hD ha hb hd orders sr sc sy

theorem one_missing {H d y g a b D c : ℤ} (R f C Y : I → ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (hd : H = 5*d-4*y-g) (le : c ≤ d)
    (orders : ∀ i, R i+3*f i ≤ 3*C i+12*Y i)
    (sr : ∑ i, R i = 6*(c+d-g+a)-3*D+2*(b-a))
    (sf : ∑ i, f i = g)
    (sc : ∑ i, C i = 3*c)
    (sy : ∑ i, Y i = y) : H ≤ 4*d+D :=
  missing R f C Y ha hb hd le orders sr sf sc sy

end TwoScalesChecks
