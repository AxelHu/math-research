import ThreeIndicators.Expression

/-! Integer expressions for the common-denominator certificate. -/

namespace ThreeIndicators
open Formula

structure RootData where
  numerator : Formula
  denominator : Formula

def rootApprox (n s m d : Formula) : RootData :=
  ⟨s*(3*n*m + sq s),d*(n*m + 3*sq s)⟩

structure Ratio where
  num : Formula
  den : Formula

def Ratio.plus (x y : Ratio) : Ratio :=
  ⟨x.num*y.den + x.den*y.num, x.den*y.den⟩

def middle (s u z m : Formula) (r a : RootData) : Ratio :=
  ⟨s*cube u*sq z*sq r.denominator*sq a.denominator,
   m*sq (r.numerator*a.denominator + r.denominator*a.numerator)⟩

def last (s x y z m n : Formula) (r a b : RootData) : Ratio :=
  let N := r.numerator
  let D := r.denominator
  let ab := a.numerator*b.denominator + b.numerator*a.denominator
  let bb := a.denominator*b.denominator
  let aa := a.numerator*b.numerator
  let T := (N+x*D)*bb + D*ab
  let U := D*aa + x*N*bb
  let F := (sq N+sq x*sq D)*bb + D*(N+x*D)*ab
  ⟨s*(x+y)*(x+z)*cube (y*z)*sq F*sq (D*bb), (s+x)*m*n*sq (T*U)⟩

def clockBound (x y z : Formula) : Ratio :=
  let s := x+y+z
  let h := sq x+sq y+sq z
  let m := sq y+sq z
  let n := sq z+sq x
  let l := sq x+sq y
  let r := rootApprox 3 s h root₃
  let a := rootApprox 2 (y+z) m root₂
  let b := rootApprox 2 (z+x) n root₂
  let c := rootApprox 2 (x+y) l root₂
  let e := Ratio.plus ⟨sq s,1⟩ (middle s x (y+z) m r a)
  let e := e.plus (middle s y (z+x) n r b)
  let e := e.plus (middle s z (x+y) l r c)
  let f := Ratio.plus (last s x y z n l r b c) (last s y z x l m r c a)
  let f := f.plus (last s z x y m n r a b)
  Ratio.plus ⟨e.num,h*e.den⟩ ⟨f.num,sq r.numerator*f.den⟩

def certificate : Ratio :=
  let u := gap₁
  let v := gap₂
  let x := 1 + u + v
  let y := 1 + v
  let h := sq x * sq y
  let q := sq (u*y) + u*v*x*y + sq (v*x)
  let r := clockBound x y 1
  let F := 12*r.den*h
  let G := r.den*q
  ⟨F*(63+6*root₃) + G*(270+37*root₃),
    F*(18*root₂+18*root₂*root₃)+12*r.num*h+G*(102*root₂+78*root₂*root₃)⟩

end ThreeIndicators
