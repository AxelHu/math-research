import EntropySubgroups.Circle.Test

/-! Representatives of circle signals and invariance under translations. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

def repr₁ (y : Torus) : ℝ := y.out - (round y.out : ℝ)

theorem repr₁_eq (y : Torus) : (repr₁ y : Torus) = y := by
  have hp : ((round y.out : ℝ) : Torus) = 0 := by
    simp
  rw [repr₁, AddCircle.coe_sub, hp, sub_zero]
  exact QuotientAddGroup.out_eq' y

theorem repr₁_norm (y : Torus) : |repr₁ y| = ‖y‖ := by
  have hn := AddCircle.norm_eq (1:ℝ) (x := y.out)
  rw [QuotientAddGroup.out_eq' y] at hn
  simpa only [repr₁, inv_one, one_mul, mul_one] using hn.symm

theorem periodic_eq {F : ℝ → ℝ} (hp : Function.Periodic F 1) {u v : ℝ}
    (he : (u:Torus) = v) : F u = F v := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp he)
  have hx : u + n • (1:ℝ) = v := by rw [hn]; abel
  exact ((hp.zsmul n u).symm.trans (congrArg F hx))

theorem k_congr {y z : ℝ} (he : (y:Torus) = z) (t x : ℝ) :
    k t (x-y) = k t (x-z) :=
  periodic_eq (k_periodic t) (by rw [AddCircle.coe_sub, AddCircle.coe_sub, he])

theorem eval_congr {y z : ℝ} (he : (y:Torus) = z) (t : ℝ) (F : ℝ → ℝ) :
    eval t y F = eval t z F := by simp only [eval, k_congr he]

theorem eval_translate (t b y : ℝ) {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F 1) :
    eval t (b+y) F = eval t y (fun x => F (b+x)) := by
  have hp' : Function.Periodic (fun x => F (b+x)) 1 := by
    intro x
    dsimp
    rw [← add_assoc]
    exact hp _
  have hc' : Continuous (fun x => F (b+x)) := hc.comp (continuous_const.add continuous_id)
  unfold eval
  rw [← test_k hc hp, ← test_k hc' hp']
  simp only [obs, add_assoc]

variable {Ω : Type*} [Fintype Ω]

theorem h_congr {Y Z : Ω → ℝ} (w : Ω → ℝ)
    (he : ∀ i, (Y i : Torus) = Z i) (t : ℝ) : h w Y t = h w Z t := by
  have hm : p w Y t = p w Z t := by
    funext x
    exact sum_congr rfl fun i _ => congrArg (w i * ·) (k_congr (he i) t x)
  rw [h, h, hm]

theorem h_translate (w Y : Ω → ℝ) (t b : ℝ) :
    h w (fun i => Y i - b) t = h w Y t := by
  have hd (x : ℝ) : p w (fun i => Y i - b) t x = p w Y t (x+b) := by
    simp only [p, sub_sub_eq_add_sub]
  let F := fun x => p w Y t x * log (p w Y t x)
  have hp : Function.Periodic F 1 := by
    intro x
    simp only [F, p_periodic w Y t x]
  simp only [h, hd]
  refine congrArg Neg.neg ?_
  rw [intervalIntegral.integral_comp_add_right F b, zero_add, add_comm (1:ℝ)]
  simpa using hp.intervalIntegral_add_eq b 0

end EntropySubgroups.Circle
