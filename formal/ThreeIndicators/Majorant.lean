import ThreeIndicators.FinalStage

/-! The common denominator represents exactly the rational majorant in (18). -/

noncomputable section
namespace ThreeIndicators
open Formula

def stages (x y z s h m n k l a b c : ℝ) : ℝ :=
  (s^2+mid s x (y+z) m l a+mid s y (z+x) n l b+mid s z (x+y) k l c)/h +
    (late s x y z n k l b c+late s y z x k m l c a+late s z x y m n l a b)

def pairApprox (x y : ℝ) := approx 2 (Real.sqrt 2) (x+y) (x^2+y^2)
def tripleApprox (x y z : ℝ) := approx 3 (Real.sqrt 3) (x+y+z) (x^2+y^2+z^2)

def majorant (x y z : ℝ) : ℝ :=
  stages x y z (x+y+z) (x^2+y^2+z^2) (y^2+z^2) (z^2+x^2) (x^2+y^2)
    (tripleApprox x y z) (pairApprox y z) (pairApprox z x) (pairApprox x y)

variable {u v : ℝ}

theorem Represents.cancel {p : Ratio} {k : Formula} {a b c : ℝ} (hk : 0 < (sq k).eval u v)
    (hp : Represents u v p ((k.eval u v)^2*a + (k.eval u v)^2*b + (k.eval u v)^2*c)) :
    Represents u v ⟨p.num,sq k*p.den⟩ (a+b+c) := by
  rw [← mul_add,← mul_add,← eval_sq] at hp
  have h := hp.divide hk
  rwa [mul_div_cancel_left₀ _ hk.ne'] at h

theorem RootAt.num_sq {r : RootData} {a : ℝ} (h : RootAt u v r a) :
    0 < (sq r.numerator).eval u v := by
  rw [eval_sq,h.eq]
  exact pow_pos (mul_pos h.value h.pos) _

theorem represents_clock {x y z : Formula} (hx : 0 < x.eval u v) (hy : 0 < y.eval u v)
    (hz : 0 < z.eval u v) :
    Represents u v (clockBound x y z) (majorant (x.eval u v) (y.eval u v) (z.eval u v)) := by
  let s := x+y+z
  let h := sq x+sq y+sq z
  let m := sq y+sq z
  let n := sq z+sq x
  let k := sq x+sq y
  have hs : 0 < s.eval u v := by simp [s]; positivity
  have hh : 0 < h.eval u v := by simp [h]; positivity
  have hm : 0 < m.eval u v := by simp [m]; positivity
  have hn : 0 < n.eval u v := by simp [n]; positivity
  have hk : 0 < k.eval u v := by simp [k]; positivity
  have hr := approximate_root (n := 3) (k := root₃)
    (by simp) (by simp) hs hh
  have ha := approximate_root (n := 2) (k := root₂) (s := y+z)
    (by simp) (by simp) (by simp; positivity) hm
  have hb := approximate_root (n := 2) (k := root₂) (s := z+x)
    (by simp) (by simp) (by simp; positivity) hn
  have hc := approximate_root (n := 2) (k := root₂) (s := x+y)
    (by simp) (by simp) (by simp; positivity) hk
  have e := (represents_base u v s).plus (represents_middle (s := s) (x := x)
    (z := y+z) hm hr ha)
  have e := e.plus (represents_middle (s := s) (x := y) (z := z+x) hn hr hb)
  have e := e.plus (represents_middle (s := s) (x := z) (z := x+y) hk hr hc)
  have f := (represents_last (y := y) (z := z) hs hx hn hk hr hb hc).plus
    (represents_last (y := z) (z := x) hs hy hk hm hr hc ha)
  have f := f.plus (represents_last (y := x) (z := y) hs hz hm hn hr ha hb)
  have g := (e.divide hh).plus (Represents.cancel hr.num_sq f)
  simp only [s,h,m,n,k,eval_sq,eval_add,eval_2,eval_3,eval_root₂,eval_root₃] at g
  exact g

theorem represents_majorant (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Represents u v rationalClock (majorant (1+u+v) (1+v) 1) := by
  have hx : 0 < eval u v (1+gap₁+gap₂) := by simp; positivity
  have hy : 0 < eval u v (1+gap₂) := by simp; positivity
  have hz : 0 < eval u v 1 := by simp
  simpa [rationalClock] using represents_clock hx hy hz

theorem majorant_bound (hu : 0 ≤ u) (hv : 0 ≤ v) :
    majorant (1+u+v) (1+v) 1 ≤ gain - chi * penalty (1+u+v) (1+v) 1 :=
  rational_clock_bound hu hv (represents_majorant hu hv)

theorem majorant_strict (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u+v) :
    majorant (1+u+v) (1+v) 1 < gain - chi * penalty (1+u+v) (1+v) 1 :=
  rational_clock_strict hu hv hp (represents_majorant hu hv)

end ThreeIndicators
