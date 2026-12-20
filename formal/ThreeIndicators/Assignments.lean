import ThreeIndicators.Clock

/-!
Seven membership masses in order 1,2,3,23,31,12,123. The first two
assignments start with label 1. The other four are their cyclic rotations.
-/

noncomputable section
namespace ThreeIndicators

structure Masses where
  i : ℝ
  j : ℝ
  k : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  t : ℝ

def Masses.rotate (m : Masses) : Masses := ⟨m.j,m.k,m.i,m.b,m.c,m.a,m.t⟩

structure Loads where
  front : ℝ
  next : ℝ
  alt : ℝ
  back : ℝ

def loads (x y z : ℝ) (m : Masses) : Loads :=
  ⟨x*(m.i+m.b+m.c+m.t),y*(m.j+m.a),z*(m.k+m.a),x*m.i⟩

def score (x y z : ℝ) (m : Masses) :=
  x*m.i+y*m.j+z*m.k+pairRoot y z*m.a+pairRoot z x*m.b+pairRoot x y*m.c+
    tripleRoot x y z*m.t

structure Covers (D : ℝ) (p q r : Loads) : Prop where
  ijk : p.front^2+p.next^2+r.back^2 ≤ D
  ikj : p.front^2+p.alt^2+q.back^2 ≤ D
  jki : q.front^2+q.next^2+p.back^2 ≤ D
  jik : q.front^2+q.alt^2+r.back^2 ≤ D
  kij : r.front^2+r.next^2+q.back^2 ≤ D
  kji : r.front^2+r.alt^2+p.back^2 ≤ D

def assignmentBound (D x y z : ℝ) (m : Masses) :=
  Covers D (loads x y z m) (loads y z x m.rotate) (loads z x y m.rotate.rotate)

def linear (x y z l a b c : ℝ) (w : Loads) :=
  firstCoeff x l*w.front + secondCoeff y a l*w.next +
    secondCoeff z a l*w.alt + lastCoeff x b c l*w.back

def budget (s x y z : ℝ) (w : Loads) :=
  startProb s x*w.front^2 + nextProb s x y z*w.next^2 +
    nextProb s x z y*w.alt^2 + endProb s x y z*w.back^2

theorem split_linear (x y z l a b c : ℝ) (m : Masses) :
    linear x y z l a b c (loads x y z m) +
    linear y z x l b c a (loads y z x m.rotate) +
    linear z x y l c a b (loads z x y m.rotate.rotate) =
      x*m.i+y*m.j+z*m.k+(y^2+z^2)/a*m.a+(z^2+x^2)/b*m.b+(x^2+y^2)/c*m.c+
        (x^2+y^2+z^2)/l*m.t := by
  unfold linear firstCoeff secondCoeff lastCoeff
  simp only [loads,Masses.rotate]
  ring

variable {x y z s l a b c : ℝ}

theorem sq_cancel {a b : ℝ} (ha : 0 < a) (h : a^2 = b) : b/a = a := by
  rw [← h,sq, mul_div_cancel_right₀ _ ha.ne']

theorem split_score (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (m : Masses) :
    let l := tripleRoot x y z
    let a := pairRoot y z
    let b := pairRoot z x
    let c := pairRoot x y
    linear x y z l a b c (loads x y z m) +
    linear y z x l b c a (loads y z x m.rotate) +
    linear z x y l c a b (loads z x y m.rotate.rotate) = score x y z m := by
  dsimp only
  rw [split_linear,sq_cancel (pairRoot_pos hy hz) (pairRoot_sq y z),
    sq_cancel (pairRoot_pos hz hx) (pairRoot_sq z x),
    sq_cancel (pairRoot_pos hx hy) (pairRoot_sq x y),
    sq_cancel (tripleRoot_pos hx hy hz) (tripleRoot_sq x y z),score]

theorem single_budget (k t m : ℝ) {p : ℝ} (hp : 0 < p) :
    2*t*(k*m) ≤ k^2/p+t^2*(p*m^2) := by
  field_simp
  nlinarith only [sq_nonneg (k-t*p*m)]

theorem block_budget (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (t l a b c : ℝ) (w : Loads) :
    2*t*linear x y z l a b c w ≤ block s x y z l a b c + t^2 * budget s x y z w := by
  have h₁ : 0 < startProb s x := div_pos hx hs
  have h₂ : 0 < nextProb s x y z := by unfold nextProb; positivity
  have h₃ : 0 < nextProb s x z y := by unfold nextProb; positivity
  have h₄ : 0 < endProb s x y z := by unfold endProb; positivity
  unfold linear block budget
  linarith only [single_budget (firstCoeff x l) t w.front h₁,
    single_budget (secondCoeff y a l) t w.next h₂,
    single_budget (secondCoeff z a l) t w.alt h₃,
    single_budget (lastCoeff x b c l) t w.back h₄]

end ThreeIndicators
