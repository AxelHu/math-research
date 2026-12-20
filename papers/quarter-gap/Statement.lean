import QuarterGap

/-! Standalone finite-window statement in ordinary sums, floors,
probabilities and natural logarithms. No spatial regularity hypothesis. -/

noncomputable section

namespace FiniteWindow

open Real Finset

variable {A : Type*} [Fintype A]

def cellMass (p : A → ℝ) (X : A → ℤ) (a : A) : ℝ :=
  ∑ b ∈ univ with X b = X a, p b

def entropy (p : A → ℝ) (X : A → ℤ) : ℝ :=
  ∑ a, p a * (-log (cellMass p X a))

def duration (p X : A → ℝ) (k : ℕ) (a : A) : ℕ :=
  ⌊((k : ℝ)*log 2 - -log (cellMass p (fun b => ⌊X b⌋) a)) / log 2⌋₊

def localDeficit (p X Y : A → ℝ) (k : ℕ) (r C : ℝ) (a : A) : ℝ :=
  let t := duration p X k
  let tests := (range (k+1) ×ˢ (univ : Finset A)).filter (fun q => t q.2 = t a)
  let hasTest : tests.Nonempty := ⟨(0,a),by simp [tests]⟩
  let ratio (q : ℕ × A) :=
    (∑ j ∈ univ with ⌊X j⌋ = ⌊X q.2⌋ ∧
        |Y j-Y a| ≤ C * exp (qDiff k q.1), p j) /
      cellMass p (fun j => ⌊X j⌋) q.2 * exp (r * (↑(min q.1 (t a)) * log 2))
  log (max (5+4*C) (tests.sup' hasTest ratio))
where
  qDiff (n i : ℕ) := (n : ℝ)*log 2 - (i : ℝ)*log 2

theorem finite_window (p X Y : A → ℝ) (hp : ∀ a, 0 < p a) (hn : ∑ a, p a = 1)
    (k : ℕ) (r C w : ℝ) (hC : 1 ≤ C) (hr : r ≤ 1) (hw : 0 ≤ w)
    (hx : ∀ a, 0 ≤ X a ∧ X a < (2 : ℝ)^k) (hy : ∀ a b, |Y b - Y a| ≤ C * 2^k) :
    let f := r-w
    (k : ℝ)*log 2 * f + (1-f)*entropy p (fun j => ⌊X j⌋) -
      (3*(∑ a, p a * localDeficit p X Y k r C a) + log 2 + 2*log (k+1) + (1-f)) ≤
      (∑ m : Fin (2^k), (1/(2 : ℝ)^k) *
        entropy p (fun j => ⌊X j + (1 + m.val / (2 : ℝ)^k) * Y j⌋)) -
        w * ∑ a, p a * ((duration p X k a : ℝ) * log 2) :=
  QuarterGap.explicit_window ⟨p,hp,hn⟩ hC hr hw hx hy

theorem contacts {B F v u s x z y w X : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hv' : v < 1)
    (hx : 1 < x) (hX : x ≤ X) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hB : B = 1-v*u*s) (hz : u*(z-s) = x-1) (hl : u*(w-s) = y-1)
    (hh : 1-v*u*z/x ≤ F) (hℓ : y-v*u*w ≤ F) :
    let a := 1-1/X
    B-F ≤ a*v*(1-v)/(1-v+a*v) ∧
      a*v*(1-v)/(1-v+a*v) ≤ a/(1+sqrt a)^2 ∧ a/(1+sqrt a)^2 < 1/4 := by
  obtain ⟨ha,ha'⟩ := QuarterGap.entropy_parameter (hx.trans_le hX)
  exact ⟨QuarterGap.contact_bound hu hv hv' hx hX hy hw hB hz hl hh hℓ,
    QuarterGap.envelope_peak ha hv hv',QuarterGap.strict_quarter ha ha'⟩

theorem profile {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hv' : v < 1) :
    let r := (1-v)/(1-v+a*v)
    let L := 1-(1-a)*r
    0 < r ∧ r < 1 ∧ 1-L*v = r ∧
      1-(1-r)*v-max r (1-L*v) = a*v*(1-v)/(1-v+a*v) :=
  QuarterGap.exact_profile ha hv hv'

#print axioms finite_window
#print axioms contacts
#print axioms profile

end FiniteWindow
