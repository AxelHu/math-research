import Mathlib.Algebra.Order.Ring.Int

/-! Signed orders in Sections 4 and 6. R denotes three times R₀.
Every valuation here is finite; a zero entry outside the charge
can be handled by increasing its order arbitrarily. -/
namespace QuinticScales

theorem common_orders (n w R h j k κ f e G V Φ : ℤ)
    (hk : 0 ≤ 2*k+κ) (hk' : 0 ≤ κ) (hj : 0 ≤ j)
    (hn : n=h-2*k-κ) (hw : w=h-j) (hr : R=3*n+w) (he : e=f+h-k)
    (lJ : 4*e ≤ 2*κ+2*h+min (8*G) (2*V))
    (lI : 4*e ≤ 2*κ+2*j+min (8*G) (2*V))
    (pI : 4*e ≤ 2*κ+j+Φ) :
    n+f ≤ e ∧ n+max 0 w+2*f ≤ 4*G ∧ n+max 0 w+2*f ≤ V ∧
    R+4*f+2*k+κ ≤ Φ ∧ w ≤ n+2*k+κ ∧
    (3*e < R+3*f → 0 < n ∧ 0 < w ∧ k+2*κ < n ∧ e ≤ n+w+f) := by omega

theorem paired (n w R k κ f e : ℤ)
    (hk : 0 ≤ 2*k+κ) (hk' : 0 ≤ κ) (hf : 0 ≤ f)
    (hr : R=3*n+w) (he : e=n+f+k+κ)
    (hw : w ≤ n+2*k+κ) (cap : R ≤ 6*f) :
    R ≤ 3*e ∧ R+3*f ≤ 3*min (4*f) (e+f) := by omega

theorem single_zero (n w R s C : ℤ)
    (hw : 0 ≤ w) (h : n+w ≤ 4*s) (hr : R=3*n+w)
    (c : n ≤ C) : 2*R ≤ 3*C+12*s ∧ R ≤ 12*s := by omega

/-- The two entries of a paired flag lose at most the contact
shortfall. Its partner gains f when an entry vanishes identically. -/
theorem unit_transfer (s t R e f : ℤ)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : R ≤ 3*e + 12*s) (h' : R ≤ 3*e + 12*t) :
    2*R ≤ 2*min R (3*e) + 12*(s+t) ∧
    R+3*f ≤ min (R+3*f) (3*(e+f)) + 12*min s t := by omega

theorem early_unit (n w R s t f e H : ℤ)
    (hw : 0 ≤ w) (hn : 0 < n) (hf : 0 ≤ f)
    (hr : R=3*n+w) (he : n+f ≤ e)
    (low : n+w+f ≤ H) (high : H ≤ 6*s+f)
    (same : s ≤ t ∨ t=H) :
    R ≤ 3*e+12*s ∧ R ≤ 3*e+12*t := by omega

theorem early_nonunit (n w R s t e H : ℤ)
    (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : 0 < n)
    (hr : R=3*n+w) (he : n ≤ e)
    (low : n+w ≤ H) (high : H ≤ t ∨ (s ≤ t ∧ H ≤ 5*s+t)) :
    2*R ≤ min (R-8*t) (3*e) + min R (3*e)+12*(s+t) ∧
    R ≤ min (R-8*t) (3*e)+12*t ∧ R ≤ 3*H+12*s := by omega

theorem late_contact (s v f n w R e k κ : ℤ)
    (hk : 0 ≤ 2*k+κ) (hk' : 0 ≤ κ) (hf : 0 ≤ f)
    (hr : R=3*n+w) (he : e=n+f+k+κ)
    (hsum : n+w ≤ 24*s+4*v+2*f) (hw : w ≤ n+2*k+κ) :
    R ≤ 3*e+12*s+2*v := by omega

theorem late_nonunit (s t v R e : ℤ)
    (hs : 0 ≤ s) (hv : 0 < v) (ht : t=s+v)
    (h : R ≤ 3*e+12*s+2*v) :
    2*R ≤ min (R-8*t) (3*e) + min R (3*e)+12*(s+t) ∧
    R ≤ min (R-8*t) (3*e)+12*t := by omega

/-- Here the missing coordinate is the first, so the second has
order H by orthogonality to T. The leading-term hypothesis is the
order consequence of P₁=α a₁^16+β x^4 with α a unit. -/
theorem late_missing (n w s v R e H beta p : ℤ)
    (hs : 0 ≤ s) (hw : 0 ≤ w) (hv : 0 < v) (hr : R=3*n+w)
    (hl : e ≤ n+w) (he : R ≤ 3*e+12*s+2*v)
    (hb : min (16*s+6*v) (n+w) ≤ beta)
    (hh : min (16*s+v) (n+w) ≤ H)
    (hp : e ≤ p) (lead : 16*s < beta+4*v → p=16*s) :
    e ≤ 16*s ∧ R ≤ 3*H+12*s := by omega

end QuinticScales
