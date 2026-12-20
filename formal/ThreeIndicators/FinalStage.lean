import ThreeIndicators.Evaluation

/-! Clearing the three unsquared root denominators in the last priority stage. -/

noncomputable section
namespace ThreeIndicators
open Formula

def phi (x a b l : ℝ) : ℝ :=
  (l^2+x^2+(l+x)*(a+b))/(l*((l+x+a+b)*(a*b+x*l)))

def late (s x y z m n l a b : ℝ) : ℝ :=
  (s*(x+y)*(x+z)*(y*z)^3/((s+x)*m*n))*(phi x a b l)^2

theorem scaled_last (S Q x l a b d e f : ℝ) (hQ : 0 < Q)
    (hx : 0 < x) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    let N := l*d
    let ab := a*e*f+b*f*e
    let bb := e*f
    let aa := a*e*(b*f)
    let T := (N+x*d)*bb+d*ab
    let U := d*aa+x*N*bb
    let F := (N^2+x^2*d^2)*bb+d*(N+x*d)*ab
    S*F^2*(d*bb)^2 = N^2*(S/Q*(phi x a b l)^2)*(Q*(T*U)^2) := by
  dsimp only
  have ht : (l*d+x*d)*(e*f)+d*(a*e*f+b*f*e) = d*(e*f)*(l+x+a+b) := by ring
  have hu : d*(a*e*(b*f))+x*(l*d)*(e*f) = d*(e*f)*(a*b+x*l) := by ring
  have hf : ((l*d)^2+x^2*d^2)*(e*f)+d*(l*d+x*d)*(a*e*f+b*f*e) =
      d^2*(e*f)*(l^2+x^2+(l+x)*(a+b)) := by ring
  rw [ht,hu,hf,phi]
  have : 0 < l+x+a+b := by positivity
  have : 0 < a*b+x*l := by positivity
  field_simp

theorem represents_last {u v : ℝ} {s x y z m n : Formula} {r a b : RootData} {L A B : ℝ}
    (hs : 0 < s.eval u v) (hx : 0 < x.eval u v) (hm : 0 < m.eval u v)
    (hn : 0 < n.eval u v) (hr : RootAt u v r L) (ha : RootAt u v a A)
    (hb : RootAt u v b B) :
    Represents u v (last s x y z m n r a b) ((r.numerator.eval u v)^2 *
      late (s.eval u v) (x.eval u v) (y.eval u v) (z.eval u v) (m.eval u v) (n.eval u v) L A B) := by
  have := hr.pos
  have := ha.pos
  have := hb.pos
  have := hr.value
  have := ha.value
  have := hb.value
  constructor <;> simp only [last,eval_mul,eval_add,eval_cube,eval_sq,hr.eq,ha.eq,hb.eq]
  · positivity
  · exact scaled_last _ _ _ L A B _ _ _ (by positivity) hx hr.value ha.value hb.value

end ThreeIndicators
