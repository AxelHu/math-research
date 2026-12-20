import ThreeIndicators.Terms
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
A list for each of the four coordinates. Squaring √2 or √3 marks
the appropriate multiplicity on the list, with no signed terms.
-/

noncomputable section
namespace ThreeIndicators

def combine (a b c d : ℝ) : ℝ :=
  a + b*Real.sqrt 2 + c*Real.sqrt 3 + d*Real.sqrt 2*Real.sqrt 3

theorem combine_multiply (a b c d e f g h : ℝ) :
    combine (a*e + 2*(b*f) + 3*(c*g) + 6*(d*h))
      (a*f+b*e+3*(c*h+d*g)) (a*g+c*e+2*(b*h+d*f)) (a*h+d*e+b*g+c*f) =
      combine a b c d * combine e f g h := by
  have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h₃ : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold combine
  linear_combination -(b+d*Real.sqrt 3)*(f+h*Real.sqrt 3) * h₂
    - (c*g+2*d*h+(c*h+d*g)*Real.sqrt 2) * h₃

def Four.value (x : Four) : ℝ := combine x.a x.b x.c x.d

structure Expansion (d : ℕ) where
  a : Terms d
  b : Terms d
  c : Terms d
  f : Terms d

namespace Expansion

variable {d e : ℕ}

def plus (x : Expansion d) (y : Expansion e) : Expansion (max d e) :=
  ⟨x.a.plus y.a,x.b.plus y.b,x.c.plus y.c,x.f.plus y.f⟩

def times (x : Expansion d) (y : Expansion e) : Expansion (d+e) :=
  let ae := x.a.times y.a
  let bf := (x.b.times y.b).scale 2
  let cg := (x.c.times y.c).scale 3
  let dh := (x.f.times y.f).scale 6
  let bg := (x.c.times y.f).add (x.f.times y.c)
  let ch := (x.b.times y.f).add (x.f.times y.b)
  ⟨((ae.add bf).add cg).add dh,
   ((x.a.times y.b).add (x.b.times y.a)).add (bg.scale 3),
   ((x.a.times y.c).add (x.c.times y.a)).add (ch.scale 2),
   (((x.a.times y.f).add (x.f.times y.a)).add (x.b.times y.c)).add (x.c.times y.b)⟩

def natural (u v : ℕ) (x : Expansion d) : Four :=
  ⟨x.a.atPoint u v, x.b.atPoint u v, x.c.atPoint u v, x.f.atPoint u v⟩

def real (u v : ℝ) (x : Expansion d) : ℝ :=
  combine (x.a.atPoint u v) (x.b.atPoint u v) (x.c.atPoint u v) (x.f.atPoint u v)

@[simp] theorem natural_plus (u v : ℕ) (x : Expansion d) (y : Expansion e) :
    natural u v (x.plus y) = (natural u v x).add (natural u v y) := by
  simp [plus,natural,Four.add]

@[simp] theorem natural_times (u v : ℕ) (x : Expansion d) (y : Expansion e) :
    natural u v (x.times y) = (natural u v x).mul (natural u v y) := by
  simp [times,natural,Four.mul,mul_assoc]

@[simp] theorem real_plus (u v : ℝ) (x : Expansion d) (y : Expansion e) :
    real u v (x.plus y) = real u v x + real u v y := by
  simp [plus,real,combine]
  ring

@[simp] theorem real_times (u v : ℝ) (x : Expansion d) (y : Expansion e) :
    real u v (x.times y) = real u v x * real u v y := by
  simp [times,real]
  exact combine_multiply _ _ _ _ _ _ _ _

end Expansion

namespace Formula
open Terms

def expansion : (p : Formula) → Expansion p.deg
  | scalar n => ⟨lit 0 n,lit 0 0,lit 0 0,lit 0 0⟩
  | gap₁ => ⟨first,lit 1 0,lit 1 0,lit 1 0⟩
  | gap₂ => ⟨second,lit 1 0,lit 1 0,lit 1 0⟩
  | root₂ => ⟨lit 0 0,lit 0 1,lit 0 0,lit 0 0⟩
  | root₃ => ⟨lit 0 0,lit 0 0,lit 0 1,lit 0 0⟩
  | plus p q => (expansion p).plus (expansion q)
  | times p q => (expansion p).times (expansion q)

def eval (u v : ℝ) : Formula → ℝ
  | scalar n => n
  | gap₁ => u
  | gap₂ => v
  | root₂ => Real.sqrt 2
  | root₃ => Real.sqrt 3
  | plus p q => eval u v p + eval u v q
  | times p q => eval u v p * eval u v q

theorem expansion_count (u v : ℕ) (p : Formula) :
    p.expansion.natural u v = p.count u v := by
  induction p <;> simp [expansion,count,deg, *] <;> simp [Expansion.natural]

theorem expansion_eval (u v : ℝ) (p : Formula) :
    p.expansion.real u v = p.eval u v := by
  induction p <;> simp [expansion,eval,deg, *] <;> simp [Expansion.real,combine]

end Formula

end ThreeIndicators
