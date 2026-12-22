import EntropySlopes.Gaussian.Mixture

/-!
# Comparison of the Gaussian information curve with label entropy

The estimates in nats are asymmetric. The upper error is at most two,
and the lower error is at most six, uniformly over the signal and time.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

open EntropyIncrements.Gauss MeasureTheory

namespace Lattice

variable {Ω : Type*} [Fintype Ω]

theorem gaussian_square_add (c : ℝ) : (∫ g, g^2+c ∂std) = 1+c := by
  have h : Integrable (fun g : ℝ => g^2) std := by
    simpa using std_square_add_integrable 0
  rw [integral_add h (integrable_const _),std_sq,integral_const]
  simp

variable {w Y : Ω → ℝ} {K : Ω → ℤ} {t : ℝ}
  (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hr : Resolves Y K t)

include hw hs hr

theorem upper_curve : curve w Y t ≤ cost w K + 2 := by
  calc
    _ ≤ ∑ i, w i * ((-log (mass w K (K i))) + 2) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
      have h := integral_mono (info_integrable w Y hw hs i t)
        (std_square_add_integrable (1-log (mass w K (K i)))) (info_above hw hs hr i)
      change (∫ g, info w Y i t g ∂std) ≤ _
      refine h.trans ?_
      rw [gaussian_square_add]
      linarith
    _ = _ := by
      simp only [mul_add,sum_add_distrib,cost]
      rw [← sum_mul,hs,one_mul]

theorem lower_curve : cost w K ≤ curve w Y t + 6 := by
  have ha := cost_le hw hs K (envelope w K) (envelope_pos hw K)
  have hb : (∑ i, w i * (-log (envelope w K (K i)))) ≤ curve w Y t + 3 := by
    calc
      _ ≤ ∑ i, w i * ((∫ g, info w Y i t g ∂std) + 3) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
        have h := integral_mono (std_square_add_integrable (2+log (envelope w K (K i)))).neg
          (info_integrable w Y hw hs i t) (info_below hw hs hr i)
        simp only [Pi.neg_apply, integral_neg,gaussian_square_add] at h
        linarith
      _ = _ := by
        simp only [mul_add,sum_add_distrib]
        rw [← sum_mul,hs,one_mul]
        rfl
  linarith only [ha,hb,envelope_total hw hs K (univ.image K)]

theorem curve_close : |cost w K - curve w Y t| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith only [upper_curve hw hs hr,lower_curve hw hs hr]

end Lattice
end EntropySlopes.Gaussian
