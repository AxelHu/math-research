import ThreeIndicators.UpperRoots

/-! Interpreting the two line certificates. -/

noncomputable section
namespace ThreeIndicators
open Formula

variable {u v : ℝ}

@[simp] theorem Formula.eval_4 (u v : ℝ) : eval u v 4 = 4 := by
  simpa using eval_number u v 4

theorem upper_root {n k s h : Formula}
    (hn : 0 < n.eval u v) (hk : 0 < k.eval u v)
    (hs : 0 < s.eval u v) (hh : 0 < h.eval u v) :
    RootAt u v (rootUpper n s h k)
      (high (n.eval u v) (k.eval u v) (s.eval u v) (h.eval u v)) := by
  constructor <;> simp [rootUpper,high]
  · positivity
  · positivity
  · rw [div_mul_cancel₀ _ (by positivity)]

theorem represents_lowerClock {x y z : Formula} (hx : 0 < x.eval u v) (hy : 0 < y.eval u v)
    (hz : 0 < z.eval u v) :
    Represents u v (lowerClock x y z) (minorant (x.eval u v) (y.eval u v) (z.eval u v)) := by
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
  have hr := upper_root (n := 3) (k := root₃)
    (by simp) (by simp) hs hh
  have ha := upper_root (n := 2) (k := root₂) (s := y+z)
    (by simp) (by simp) (by simp; positivity) hm
  have hb := upper_root (n := 2) (k := root₂) (s := z+x)
    (by simp) (by simp) (by simp; positivity) hn
  have hc := upper_root (n := 2) (k := root₂) (s := x+y)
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

theorem represents_lowerLine (hu : 0 ≤ u) :
    Represents u 0 lowerLine (minorant (1+u) 1 1) := by
  have hx : 0 < eval u 0 (1+gap₁) := by simp; positivity
  have hy : 0 < eval u 0 1 := by simp
  simpa [lowerLine] using represents_lowerClock hx hy hy

theorem represents_upperLine (hu : 0 ≤ u) :
    Represents u 0 upperLine (majorant (1+u) 1 1) := by
  have hx : 0 < eval u 0 (1+gap₁) := by simp; positivity
  have hy : 0 < eval u 0 1 := by simp
  simpa [upperLine] using represents_clock hx hy hy

end ThreeIndicators
