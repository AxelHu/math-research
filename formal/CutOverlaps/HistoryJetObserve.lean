import CutOverlaps.HistoryJetRegular
import CutOverlaps.HistoryJetDetect

/-! Compare all spatial derivatives detected by one small interval.
No separation of the points of the intermediate walk is needed. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open Metric DistinctPressure
local notation "seg" => Icc (0:ℝ) 1
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ψ : ℝ × P → ℝ} {r : ℝ} {p q : P}

theorem observe (reg : Regular Ψ (n+1) r M) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r)
    {a b h : ℝ} (pos : 0 < h) (unit : h ≤ 1) (room : a + n*h ≤ b)
    (sub : Icc a b ⊆ seg)
    (close : ∀ t ∈ Icc a b, |Ψ (t,q) - Ψ (t,p)| ≤ 2*h^(2^n)) :
    ∀ j ≤ n, |iteratedDeriv j (fun t => Ψ (t,q)) a -
      iteratedDeriv j (fun t => Ψ (t,p)) a| ≤ 3^n * (2*M) * h := by
  let g (t : ℝ) := Ψ (t,q) - Ψ (t,p)
  have dif (t : ℝ) (ht : t ∈ seg) (j : ℕ) :
      iteratedDeriv j g t =
        iteratedDeriv j (fun y => Ψ (y,q)) t - iteratedDeriv j (fun y => Ψ (y,p)) t :=
    iteratedDeriv_fun_sub (reg.spatial hq t ht).contDiffAt (reg.spatial hp t ht).contDiffAt
  have bound (t) (ht : t ∈ Icc a b) : Bound g t (n+1) (2*M) := by
    intro j hj le
    rw [dif t (sub ht),two_mul]
    have e := abs_sub_le (iteratedDeriv j (fun y => Ψ (y,q)) t) 0
      (iteratedDeriv j (fun y => Ψ (y,p)) t)
    rw [sub_zero,zero_sub,abs_neg] at e
    exact e.trans (add_le_add (reg.slice hq (sub ht) j hj le)
      (reg.slice hp (sub ht) j hj le))
  have an : AnalyticOnNhd ℝ g (Icc a b) :=
    fun t ht => (reg.spatial hq _ (sub ht)).sub (reg.spatial hp _ (sub ht))
  have m : 2 ≤ 2*M := le_mul_of_one_le_right (by norm_num) reg.large
  have a0 : a ≤ b := le_trans (le_add_of_nonneg_right (by positivity)) room
  intro j hj
  rw [←dif _ (sub ⟨le_rfl,a0⟩)]
  exact detect n (le_trans (by norm_num) m) pos unit room an bound
    (fun t ht => (close t ht).trans (mul_le_mul_of_nonneg_right m (by positivity))) j hj

end CutOverlaps.History.Jet
