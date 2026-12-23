import CutOverlaps.HistoryCylinderBucket

/-! Sign is included explicitly. In particular, a change of
orientation of the outer or inner contraction costs no new scale. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {m : ℕ} {x y L H γ δ : ℝ} {u v : ℝ → ℝ}

private theorem ratio (sm : γ ≤ Real.log (1+δ)) (pd : 0 < δ)
    (hx : 0 < x) (hy : 0 < y) (eq : Real.log y - Real.log x ≤ γ) :
    y ≤ (1+δ)*x := by
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) hx.ne']
  linarith only [eq,sm]

theorem relative_gap (sm : γ ≤ Real.log (1+δ)) (pd : 0 < δ)
    (hx : 0 < |x|) (hy : 0 < |y|)
    (eq : abs (Real.log |y| - Real.log |x|) ≤ γ)
    (sign : (0 ≤ x) ↔ (0 ≤ y)) : |y-x| ≤ δ * |x| := by
  have mag : |y-x| = abs (|y| - |x|) := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h,abs_of_nonneg (sign.mp h)]
    have neg : y < 0 := lt_of_not_ge (sign.not.mp h)
    rw [abs_of_neg neg,abs_of_neg (lt_of_not_ge h),neg_sub_neg,abs_sub_comm]
  rw [mag]
  have first := ratio sm pd hx hy (abs_sub_le_iff.mp eq).1
  have second := ratio sm pd hy hx (abs_sub_le_iff.mp eq).2
  refine abs_sub_le_iff.mpr ⟨by linarith only [first],?_⟩
  rcases le_total |y| |x| with le|le
  · linarith only [second,mul_le_mul_of_nonneg_left le pd.le]
  exact (sub_nonpos.mpr le).trans (by positivity)

def stamp (m : ℕ) (H γ : ℝ) (u : ℝ → ℝ) : Stamp m :=
  (bucket m H γ (u 0),decide (0 ≤ gap u),bucket m H γ (Real.log |gap u|))

def Limited (u : ℝ → ℝ) (H : ℝ) (m : ℕ) : Prop :=
  0 < |gap u| ∧ |u 0| ≤ H*m ∧ abs (Real.log |gap u|) ≤ H*m

theorem tagged (pd : 0 < δ) (H : ℝ) :
    ∃ γ : ℝ, ∀ᶠ m : ℕ in atTop, ∀ {u v : ℝ → ℝ},
      Limited u H m → Limited v H m → stamp m H γ u = stamp m H γ v → Tag u v δ := by
  let γ := min δ (Real.log (1+δ))
  have pg : 0 < γ := lt_min pd (Real.log_pos (by linarith))
  refine ⟨γ,?_⟩
  filter_upwards [bucket_eventually pg H] with m p
  intro u v hu hv eq
  obtain ⟨left,h⟩ := Prod.mk.inj eq
  obtain ⟨sign,right⟩ := Prod.mk.inj h
  refine ⟨hu.1,(bucket_near pg p hu.2.1 hv.2.1 left).trans (min_le_left _ _),?_⟩
  exact relative_gap (min_le_right _ _) pd hu.1 hv.1
    (bucket_near pg p hu.2.2 hv.2.2 right) (by simpa using sign)

end CutOverlaps.History.Cylinder
