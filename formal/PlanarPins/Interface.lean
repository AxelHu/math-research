import IrregularPins

/-! The planar equality argument takes only one angular interval at a time. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


/-- t is the pin exponent, and source t is the other coordinate of the
critical line. rho t is the depth where the spatial conditional saturates. -/
def source (t : ℝ) := (5-t)/3
def rho (t : ℝ) := (2-t)/3
def stop (t : ℝ) := (1+t)/3
def bend (t : ℝ) := 2*stop t-1

def pinFloor (t u : ℝ) := min (2*u) (min (u+bend t) t)
def sourceFloor (t u : ℝ) := min (2*u) (u+rho t)
def spatial (t u : ℝ) := min u (rho t)

def credit (X : ℝ → ℝ) (u : ℝ) := u+X (1-u)-X 1

/-- The raw dyadic child cap is two, for both coordinates of the source.
The spatial function is not assumed to be 1-Lipschitz. Only intervals
strictly inside the admissible region are tested. -/
structure Steps (t : ℝ) (f X : ℝ → ℝ) : Prop where
  floor : 1/2 < t
  cap : t ≤ 2
  pin : Profile 2 t f
  space : Profile 2 0 X
  charge : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 2*b < 1+a →
    X (1-a)-X (1-b)+L f 1 a b ≤ b-a

variable {t a b : ℝ} {f X : ℝ → ℝ} (S : Steps t f X)

theorem reflect (hy : a ∈ Icc (0:ℝ) 1) : 1-a ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩

theorem half (F : Profile 2 t f) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    f b/2 - f a/2 ≤ L f 1 a b := by
  apply L_lower F ha hab hb
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ha.trans hu.1,hu.2.trans hb⟩
  linarith only [F.mono ⟨ha,hab.trans hb⟩ hu' hu.1,F.slope hu'.1 hu.2 hb]

namespace Steps

include S

theorem step (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hr : 2*b ≤ 1+a) :
    credit X a + L f 1 a b ≤ credit X b := by
  unfold credit
  by_contra! h
  let e := credit X a + L f 1 a b - credit X b
  have he : 0 < e := sub_pos.mpr h
  let y := max ((a+b)/2) (b-e/4)
  have hy : y < b := max_lt (by linarith only [hab]) (by linarith only [he])
  have ha' : a < y := lt_of_lt_of_le (by linarith only [hab] : a < (a+b)/2) (le_max_left _ _)
  have hl : b-e/4 ≤ y := le_max_right _ _
  have hx := S.space.slope (x:=1-b) (y:=1-y) (by linarith)
    (by linarith only [hy]) (by linarith only [ha,ha'])
  have hc := S.charge a y ha ha' (hy.le.trans hb) (by linarith only [hy,hr])
  have hp := L_increment S.pin 1 ha ha'.le hy.le hb
  unfold e credit at hl
  linarith only [hl,hx,hc,hp,h]

theorem short_half (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    credit X a + (f b/2-f a/2) ≤ credit X b := by
  refine short_walk (R:=fun x => f x/2) ha hab hb ?_
  intro x y hx hxy hy hr
  exact (add_le_add le_rfl (half S.pin hx hxy.le hy)).trans (S.step hx hxy hy hr)

theorem half_gain (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    credit X a + (f b/2-f a/2) ≤ credit X b := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  apply close_right h (p:=fun y => y ∈ Icc a b ∧ credit X a + (f y/2-f a/2) ≤ credit X y)
    _ (fun y hy => ⟨⟨hy.1,hy.2.le⟩,S.short_half ha hy.1 (hy.2.trans_le hb)⟩) |>.2
  have hg : ContinuousOn (credit X) (Icc a b) := by
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.add continuousOn_id
    exact S.space.cont.comp (continuousOn_const.sub continuousOn_id)
      (fun _ hy => reflect ((Icc_subset_Icc ha hb) hy))
  exact isClosed_Icc.isClosed_le (continuousOn_const.add
    (((S.pin.cont.mono (Icc_subset_Icc ha hb)).div_const _).sub continuousOn_const)) hg

theorem mono : MonotoneOn (credit X) (Icc 0 1) := by
  intro x hx y hy hxy
  linarith only [S.half_gain hx.1 hxy hy.2,S.pin.mono hx hy hxy]

end Steps

end PlanarPins
