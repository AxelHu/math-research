import ThreeIndicators.Comparison

/-!
The probabilities of the first, second and last labels. The four
terms in a block correspond to one first label, its two successors,
and the same label in last position.
-/

noncomputable section
namespace ThreeIndicators

def startProb (s x : ℝ) := x/s
def nextProb (s x y z : ℝ) := x*y/(s*(y+z))
def endProb (s x y z : ℝ) := y*z*(s+x)/(s*(x+y)*(x+z))

def firstCoeff (x l : ℝ) := x/l
def secondCoeff (y a l : ℝ) := y*(1/a-1/l)
def lastCoeff (x a b l : ℝ) := 1+x/l-x/a-x/b

def block (s x y z l a b c : ℝ) :=
  (firstCoeff x l)^2/startProb s x +
  ((secondCoeff y a l)^2/nextProb s x y z + (secondCoeff z a l)^2/nextProb s x z y) +
  (lastCoeff x b c l)^2/endProb s x y z

def clock (x y z : ℝ) : ℝ :=
  let s := x+y+z
  let l := tripleRoot x y z
  let a := pairRoot y z
  let b := pairRoot z x
  let c := pairRoot x y
  block s x y z l a b c + block s y z x l b c a + block s z x y l c a b

variable {x y z s l a b c : ℝ}

theorem start_split (hs : 0 < s) (hy : 0 < y) (hz : 0 < z) (x : ℝ) :
    startProb s x = nextProb s x y z + nextProb s x z y := by
  unfold startProb nextProb
  rw [add_comm z y,← add_div]
  field_simp

theorem end_split (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : s = x+y+z) :
    endProb s x y z = nextProb s y z x + nextProb s z y x := by
  subst s
  unfold endProb nextProb
  rw [add_comm z x,add_comm y x]
  field_simp
  ring

theorem first_identity (hx : 0 < x) (hs : 0 < s) (hl : 0 < l) :
    (firstCoeff x l)^2/startProb s x = s*x/l^2 := by
  unfold firstCoeff startProb
  field_simp

theorem second_identity (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (ha : 0 < a) (he : l^2 = a^2+x^2) :
    (secondCoeff y a l)^2/nextProb s x y z + (secondCoeff z a l)^2/nextProb s x z y =
      mid s x (y+z) (a^2) l a / l^2 := by
  have hd : 1/a-1/l = x^2/(a*l*(l+a)) := by
    field_simp
    linarith only [he]
  unfold secondCoeff nextProb mid
  rw [hd,add_comm z y]
  field_simp

theorem last_factorization (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (he : l^2+x^2 = a^2+b^2) (hd : (a*b-x*l)*(a*b+x*l) = (y*z)^2) :
    lastCoeff x a b l = (y*z)^2/(a*b)*phi x a b l := by
  unfold lastCoeff phi
  rw [← hd]
  have : 0 < l+x+a+b := by positivity
  have : 0 < a*b+x*l := by positivity
  field_simp
  linear_combination x*l * he

theorem last_identity (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (he : l^2 = x^2+y^2+z^2) (hA : a^2 = z^2+x^2) (hB : b^2 = x^2+y^2) :
    (lastCoeff x a b l)^2/endProb s x y z = late s x y z (a^2) (b^2) l a b := by
  have hd : (a*b-x*l)*(a*b+x*l) = (y*z)^2 := by
    calc
      _ = (a*b)^2-(x*l)^2 := by ring
      _ = _ := by rw [mul_pow,mul_pow,he,hA,hB]; ring
  rw [last_factorization hx ha hb hl (by linarith) hd]
  unfold endProb late
  field_simp

end ThreeIndicators
