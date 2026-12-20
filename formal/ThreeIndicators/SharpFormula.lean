import ThreeIndicators.ClockCertificate

/-! A second, one-variable certificate for sharpness of the clock bound. -/

namespace ThreeIndicators
open Formula

def rootUpper (n s m d : Formula) : RootData :=
  ⟨sq (n*m)+6*n*m*sq s+sq (sq s),4*d*s*(n*m+sq s)⟩

def lowerClock (x y z : Formula) : Ratio :=
  let s := x+y+z
  let h := sq x+sq y+sq z
  let m := sq y+sq z
  let n := sq z+sq x
  let l := sq x+sq y
  let r := rootUpper 3 s h root₃
  let a := rootUpper 2 (y+z) m root₂
  let b := rootUpper 2 (z+x) n root₂
  let c := rootUpper 2 (x+y) l root₂
  let e := Ratio.plus ⟨sq s,1⟩ (middle s x (y+z) m r a)
  let e := e.plus (middle s y (z+x) n r b)
  let e := e.plus (middle s z (x+y) l r c)
  let f := Ratio.plus (last s x y z n l r b c) (last s y z x l m r c a)
  let f := f.plus (last s z x y m n r a b)
  Ratio.plus ⟨e.num,h*e.den⟩ ⟨f.num,sq r.numerator*f.den⟩

def lowerLine := lowerClock (1+gap₁) 1 1

def cubicCheck (r : Ratio) : Ratio :=
  let u := gap₁
  let h := sq (1+u)
  let w := r.den
  let p := r.num
  let f := 144*w*h
  let g := 12*w*sq u
  let j := w*cube u
  ⟨f*(18*root₂+18*root₂*root₃)+144*p*h+g*(102*root₂+78*root₂*root₃)+
      j*(1467*root₂+1029*root₂*root₃),
    f*(63+6*root₃)+g*(270+37*root₃)+j*(3606+565*root₃)⟩

def upperResidual := cubicCheck lowerLine

def upperLine := clockBound (1+gap₁) 1 1

def quarticCheck (r₀ : Ratio) : Ratio :=
  let r := cubicCheck r₀
  let j := r₀.den*sq (sq gap₁)
  ⟨4*r.den+j*(1535+427*root₃),4*r.num+j*(819*root₂+449*root₂*root₃)⟩

def lowerResidual := quarticCheck upperLine

def fifthResidual : Ratio :=
  let t := quarticCheck lowerLine
  ⟨t.den+5760*lowerLine.den*sq gap₁*cube gap₁,t.num⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem fifth_calculation : valid 767 206 fifthResidual.num fifthResidual.den = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem sharp_calculation : valid 767 206 upperResidual.num upperResidual.den = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem sharp_lower_calculation : valid 639 156 lowerResidual.num lowerResidual.den = true := by
  decide +kernel

end ThreeIndicators
