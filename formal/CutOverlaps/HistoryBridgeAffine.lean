import CutOverlaps.HistoryBridgeFit

/-! Small curvature at the anchor turns the binned affine data
into simultaneous coefficient bounds. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}

theorem straight (order : 0 < n) (an : AnalyticOnNhd ℝ H (disk r))
    (bd : ∀ x ∈ disk r, Bound H x (n+1) M)
    (room : |q| * L ≤ r) (tiny : M * (|q| * L) ≤ δ)
    (hz : z ∈ disk (|q| * L)) (base : |deriv H z - 1| ≤ 3*δ)
    (hx : x ∈ disk (|q| * L)) : |deriv H x - 1| ≤ 5*δ := by
  have sub : disk (|q| * L) ⊆ disk r := Icc_subset_Icc (neg_le_neg room) room
  have dz := sub hz
  have dx := sub hx
  have derivAn : AnalyticOnNhd ℝ (deriv H) (disk r) := fun _ h => (an _ h).deriv
  obtain ⟨t,ht,e⟩ := Jet.secant derivAn.differentiableOn dz dx
  have d : |deriv (deriv H) t| ≤ M := by
    simpa only [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] using
      bd _ ht 2 (by decide) (by omega)
  have width : |x-z| ≤ |q| * L + |q| * L := by
    have tri := abs_sub_le x 0 z
    rw [sub_zero,zero_sub,abs_neg] at tri
    exact tri.trans (add_le_add (radius.mp hx) (radius.mp hz))
  have tri := abs_sub_le (deriv H x) (deriv H z) 1
  rw [e,abs_mul] at tri
  exact tri.trans ((add_le_add
    (mul_le_mul d width (abs_nonneg _) ((abs_nonneg _).trans d)) base).trans
    (by linarith only [tiny]))

theorem affine (order : 0 < n) (sol : Solution F G H r R M n)
    (pos : 0 < |q|) (hu : Input u L) (big : 1 ≤ L) (room : |q| * L ≤ r)
    (nn : 0 ≤ δ) (tiny : M * (|q| * L) ≤ δ)
    (tag : Tag u v δ) (fit : Fits H q u v δ) :
    |H 0 / q| ≤ 8*L*δ ∧ |deriv H 0 - 1| ≤ 5*δ := by
  obtain ⟨z,hz,base⟩ := first tag fit pos sol.hol hu room
  have slope {x : ℝ} (hx : x ∈ disk (|q| * L)) := straight order sol.hol sol.bd room tiny hz base hx
  have l := zero_lt_one.trans_le big
  refine ⟨?_,slope (center (mul_pos pos l))⟩
  obtain ⟨x,hx,e⟩ := rescaled_sec pos sol.hol (hu _ zero)
    (show |(0:ℝ)| ≤ L by rw [abs_zero]; exact l.le) room
  have gap := (fit _ zero).trans (mul_le_mul_of_nonneg_left hu.span nn)
  have tilt : |(deriv H x - 1) * u 0| ≤ 5*δ*L := by
    rw [abs_mul]
    exact mul_le_mul (slope hx) (hu _ zero) (abs_nonneg _) (by positivity)
  have val : |v 0-u 0| ≤ L*δ :=
    tag.point.trans (le_mul_of_one_le_left nn big)
  rw [show normalized H q 0 = H 0 / q by simp [normalized],sub_zero] at e
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp gap,abs_le.mp tilt,abs_le.mp val,e])

end CutOverlaps.History.Scaled
