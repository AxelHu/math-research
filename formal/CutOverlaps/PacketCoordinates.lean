import CutOverlaps.PacketCovariance

/-! The diagonal data for the finite kernel arise from orthogonal
coordinates. In particular the trace equals the total energy. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {K I : Type*} [Fintype K] [Fintype I] {m : ℕ}
variable {p : Fin m → Law (Space K)} (U : Space K ≃ₗᵢ[ℝ] Space I)

def arr (p : Fin m → Law (Space K)) : Terms p I :=
  fun i a j => U ((p i).value a) j

theorem read_arg (t : I → ℝ) (x : Space K) :
    arg t (U x) = ⟪U.symm (WithLp.toLp 2 t),x⟫ := by
  rw [←U.inner_map_map,U.apply_symm_apply,PiLp.inner_apply,arg]
  exact sum_congr rfl fun j _ => by
    change t j * U x j = inner ℝ (t j) (U x j)
    exact mul_comm _ _

theorem centred_arr (hc : zeroMean p) : centred (arr U p) := by
  intro t i
  have h := congrArg (fun y => ⟪U.symm (WithLp.toLp 2 t),y⟫) (hc i)
  simp only [inner_sum,inner_smul_right,inner_zero_right] at h
  refine Eq.trans (sum_congr rfl fun a _ => ?_) h
  exact congrArg (fun z => (p i).weight a * z) (read_arg U t ((p i).value a))

theorem form {r : I → ℝ} (hd : aligned p U r) (t : I → ℝ) :
    ∑ i, second (p i).weight (projected (arr U p) t i) = ∑ j, r j * (t j)^2 := by
  let x : Space K := U.symm (WithLp.toLp 2 t)
  have e (j : I) : U x j = t j := by simp [x]
  calc
    _ = ⟪covariance p x,x⟫ := by
      rw [quadratic]
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
      have h : projected (arr U p) t i a = ⟪x,(p i).value a⟫ :=
        read_arg U t ((p i).value a)
      rw [h]
    _ = _ := by
      rw [←U.inner_map_map,PiLp.inner_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [hd x j,e j]
      change t j * (r j * t j) = r j * t j ^ 2
      ring

theorem component {r : I → ℝ} (hd : aligned p U r) (j : I) :
    ∑ i, ∑ a, (p i).weight a * (U ((p i).value a) j)^2 = r j := by
  have h := form U hd (fun l => if l = j then 1 else 0)
  simpa [second,projected,arr,arg,ite_mul,mul_ite,ite_pow] using h

theorem eigen_nonneg {r : I → ℝ} (hd : aligned p U r) (j : I) : 0 ≤ r j := by
  rw [←component U hd j]
  exact sum_nonneg fun i _ => sum_nonneg fun a _ =>
    mul_nonneg ((p i).positive a).le (sq_nonneg _)

theorem eigen_sum {r : I → ℝ} (hd : aligned p U r) : ∑ j, r j = energy p := by
  simp_rw [←component U hd]
  rw [sum_comm,energy]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [←mul_sum,←U.norm_map ((p i).value a),EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]

theorem diagonal_arr {r : I → ℝ} (hd : aligned p U r) :
    diagonal (arr U p) (fun j => Real.sqrt (r j)) := by
  intro t
  rw [form U hd]
  exact sum_congr rfl fun j _ => by rw [mul_pow,Real.sq_sqrt (eigen_nonneg U hd j)]

end CutOverlaps.Dictionary.Packet
