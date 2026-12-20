import ThreeIndicators.Loss

/-! Evaluation of positive rational expressions and the first two priority stages. -/

noncomputable section
namespace ThreeIndicators
open Formula

variable {u v : ℝ}

theorem Represents.plus {p q : Ratio} {a b : ℝ} (hp : Represents u v p a)
    (hq : Represents u v q b) : Represents u v (p.plus q) (a+b) := by
  constructor
  · exact mul_pos hp.pos hq.pos
  · simp only [Ratio.plus,eval_add,eval_mul,hp.eq,hq.eq]
    ring

theorem Represents.divide {p : Ratio} {k : Formula} {a : ℝ}
    (hp : Represents u v p a) (hk : 0 < k.eval u v) :
    Represents u v ⟨p.num,k*p.den⟩ (a/k.eval u v) := by
  constructor
  · exact mul_pos hk hp.pos
  · simp only [eval_mul,hp.eq]
    field_simp

theorem represents_base (u v : ℝ) (s : Formula) :
    Represents u v ⟨sq s,1⟩ ((s.eval u v)^2) := by
  constructor <;> simp

structure RootAt (u v : ℝ) (r : RootData) (a : ℝ) : Prop where
  pos : 0 < r.denominator.eval u v
  value : 0 < a
  eq : r.numerator.eval u v = a * r.denominator.eval u v

def approx (n k s h : ℝ) : ℝ := s*(3*n*h+s^2)/(k*(n*h+3*s^2))

theorem approximate_root {n k s h : Formula}
    (hn : 0 < n.eval u v) (hk : 0 < k.eval u v)
    (hs : 0 < s.eval u v) (hh : 0 < h.eval u v) :
    RootAt u v (rootApprox n s h k)
      (approx (n.eval u v) (k.eval u v) (s.eval u v) (h.eval u v)) := by
  constructor <;> simp [rootApprox,approx]
  · positivity
  · positivity
  · have hp : 0 < k.eval u v * (n.eval u v*h.eval u v + 3*(s.eval u v)^2) := by
      positivity
    rw [div_mul_cancel₀ _ hp.ne']

def mid (s x z m l a : ℝ) := s*x^3*z^2/(m*(l+a)^2)

theorem represents_middle {s x z m : Formula} {r a : RootData} {L A : ℝ}
    (hm : 0 < m.eval u v) (hr : RootAt u v r L) (ha : RootAt u v a A) :
    Represents u v (middle s x z m r a) (mid (s.eval u v) (x.eval u v) (z.eval u v)
      (m.eval u v) L A) := by
  have := hr.pos
  have := ha.pos
  have := hr.value
  have := ha.value
  constructor <;> simp only [middle,eval_mul,eval_add,eval_cube,eval_sq,hr.eq,ha.eq,mid]
  · positivity
  · have hp : 0 < L+A := by positivity
    field_simp

end ThreeIndicators
