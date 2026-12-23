import CutOverlaps.PacketGainBlHarnack

/-! A fixed gap between radii gives the uniform Lipschitz control
of the logarithm, in addition to bounded growth. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}


theorem nearby {h : ℂ → ℝ} (hr : 0 < r)
    (harmonic : HarmonicOnNhd h (closedBall c (4*r)))
    (nonnegative : ∀ z ∈ closedBall c (4*r), 0 ≤ h z)
    (hy : dist y c ≤ r) (hz : dist z c ≤ r) :
    h z ≤ (1+2*dist z y/r)*h y := by
  have inner : closedBall y (3*r) ⊆ closedBall c (4*r) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    exact (dist_triangle x y c).trans (by linarith only [hx,hy])
  have close := (dist_triangle z c y).trans (add_le_add hz (by rwa [dist_comm] : dist c y ≤ r))
  have pos : 0 < 3*r - dist z y := by linarith only [close,hr]
  have one := harnack (harmonic.mono inner)
    (fun _ hx => nonnegative _ (inner (sphere_subset_closedBall hx))) (sub_pos.mp pos)
  have nn := nonnegative y (mem_closedBall.mpr (by linarith only [hy,hr]))
  refine one.trans (mul_le_mul_of_nonneg_right ?_ nn)
  have cmp : (3*r + dist z y) / (3*r - dist z y) =
      1 + 2*dist z y/(3*r - dist z y) := by
    field_simp
    ring
  rw [cmp]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) hr (by linarith only [close]))

theorem stable {h : ℂ → ℝ} (hr : 0 < r)
    (harmonic : HarmonicOnNhd h (closedBall c (4*r)))
    (nonnegative : ∀ z ∈ closedBall c (4*r), 0 ≤ h z)
    (hw : dist w c ≤ r) (anchor : h w ≤ B) :
    (∀ y, dist y c ≤ r → h y ≤ 5*B) ∧
    (∀ y z, dist y c ≤ r → dist z c ≤ r →
      |h y - h z| ≤ 10*B/r*dist y z) := by
  have upper (y) (hy : dist y c ≤ r) : h y ≤ 5*B := by
    refine (nearby hr harmonic nonnegative hw hy).trans ?_
    have le : 1+2*dist y w/r ≤ 5 := by
      have bound : dist y w ≤ 2*r := by
        linarith only [dist_triangle_right y w c,hy,hw]
      have := (div_le_iff₀ hr).mpr (show 2*dist y w ≤ 4*r by linarith only [bound])
      linarith only [this]
    exact mul_le_mul le anchor (nonnegative w
      (mem_closedBall.mpr (by linarith only [hw,hr]))) (by norm_num)
  have step (y z) (hy : dist y c ≤ r) (hz : dist z c ≤ r) :
      h y - h z ≤ 10*B/r*dist y z := by
    have d := nearby hr harmonic nonnegative hz hy
    have p := mul_le_mul_of_nonneg_left (upper z hz)
      (show 0 ≤ 2*dist y z/r by positivity)
    refine le_trans ?_ (p.trans_eq (show _ = 10*B/r*dist y z by ring))
    rw [add_mul,one_mul] at d
    linarith only [d]
  refine ⟨upper,fun y z hy hz => abs_sub_le_iff.mpr ⟨step y z hy hz,?_⟩⟩
  rw [dist_comm]
  exact step z y hz hy

end DistinctPressure.PacketGain.Localization
