import CutOverlaps.HistoryDiskTag

/-! The tag cardinality is bounded by (n+1)^10 independently
of all precision constants and all exterior word lengths. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

open Cylinder
variable {δ H : ℝ}

theorem tag_exists (pd : 0 < δ) (H : ℝ) (big : 1 ≤ H) :
    ∃ t : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f g : ℂ → ℂ,
      Limit f H n → Limit g H n → record n H t f = record n H t g → Tagged f g δ := by
  let t := min (δ/4) (Real.log (1+δ/2))
  have pt : 0 < t := lt_min (by positivity) (Real.log_pos (by linarith))
  refine ⟨t,?_⟩
  filter_upwards [bucket_eventually pt H,eventually_ge_atTop 1] with n high hn
  intro f g hf hg eq
  obtain ⟨first,h⟩ := Prod.mk.inj eq
  obtain ⟨orient,amount⟩ := Prod.mk.inj h
  have size : 1 ≤ H*n := one_le_mul_of_one_le_of_one_le big (by exact_mod_cast hn)
  have small : 2*t ≤ δ/2 := by
    have : t ≤ δ/4 := min_le_left _ _
    linarith
  refine ⟨(two_close pt high hf.1 hg.1 first).trans (small.trans (half_le_self pd.le)),
    phase_close hf.2.1 hg.2.1 ?_ ?_⟩
  · exact (two_close pt high ((unitVec_norm hf.2.1).trans_le size)
      ((unitVec_norm hg.2.1).trans_le size) orient).trans small
  have logs := bucket_near pt high hf.2.2 hg.2.2 amount
  have result := relative_gap (x := ‖deriv f 0‖) (y := ‖deriv g 0‖)
    (γ := t) (δ := δ/2) (min_le_right _ _) (half_pos pd)
    (abs_pos.mpr hf.2.1.ne') (abs_pos.mpr hg.2.1.ne')
    (by simpa only [abs_of_pos hf.2.1,abs_of_pos hg.2.1] using logs)
    (iff_of_true (norm_nonneg _) (norm_nonneg _))
  simpa only [abs_of_pos hf.2.1] using result

namespace Ground
variable (p : Ground F K D I V i q)
include p

theorem tag_rate (pd : 0 < δ) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ tag : List A → Disks.Stamp n,
      ∀ w v : List A, w.length ≤ B*n → v.length ≤ B*n → tag w = tag v →
        Tagged (RealMultipliers.word φ w) (RealMultipliers.word φ v) δ := by
  let J := p.P*B
  let H := max p.C ((J:ℝ)*|Real.log (period 1)|)
  obtain ⟨t,ok⟩ := tag_exists pd H (p.one.trans (le_max_left _ _))
  filter_upwards [ok,eventually_ge_atTop 1] with n ready hn
  have lim (w : List A) (len : w.length ≤ B*n) : Limit (RealMultipliers.word φ w) H n := by
    have pos := p.large w p.center
    have low : period (J*n) ≤ ‖deriv (RealMultipliers.word φ w) 0‖ :=
      (Jet.anti (by unfold J;rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ len)).trans
        (p.slope w p.center).1
    have l := Real.log_le_log (period_pos _) low
    rw [show J*n = J*n*1 by simp,Jet.power,Real.log_pow,Nat.cast_mul] at l
    have cpos := zero_lt_one.trans_le p.one
    have top : p.C ≤ H*n := (le_max_left _ _).trans
      (le_mul_of_one_le_right (cpos.le.trans (le_max_left _ _)) (by exact_mod_cast hn))
    refine ⟨(p.boundI (p.stays w p.origin)).trans top,pos,?_⟩
    rw [abs_of_nonpos (Real.log_nonpos pos.le (p.slope w p.center).2)]
    refine (neg_le_neg l).trans ?_
    calc
      _ = J*(-Real.log (period 1))*(n:ℝ) := by ring
      _ ≤ H*n := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg J)).trans
          (le_max_right _ _)) (Nat.cast_nonneg n)
  exact ⟨fun w => record n H t (RealMultipliers.word φ w),fun w v hw hv =>
    ready _ _ (lim w hw) (lim v hv)⟩


end Ground

end CutOverlaps.History.Disks
