import EntropySecondOrder.Lowering
import EntropySecondOrder.Frozen
import EntropySecondOrder.MatrixPower
import EntropyIncrements.GaussData
import EntropyIncrements.Profile

/-!
# The complete flow for a finite real signal

Each matrix is built from the actual finite family and its Gaussian
posteriors. The Fisher curve controls all integrals, with a majorant
independent of the matrix size.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open EntropyIncrements

theorem profile_integrable {a : ℝ} (P : Profile a) : Integrable P.f := by
  have ht := P.finish.sub (P.start.comp (tendsto_neg_atTop_atBot (G := ℝ)))
  apply integrable_of_intervalIntegral_norm_tendsto _
    (fun t : ℝ => P.cont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id
  apply ht.congr'
  filter_upwards with t
  simp only [Real.norm_of_nonneg (P.nonneg _),Function.comp_apply,id]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P.F)
    (fun t _ => P.df t) (P.cont.intervalIntegrable _ _)).symm

theorem profile_integral {a : ℝ} (P : Profile a) : ∫ t, P.f t = a := by
  rw [integral_of_hasDerivAt_of_tendsto P.df (profile_integrable P) P.start P.finish,sub_zero]

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)

def dK (d : ℕ) (t : ℝ) :=
  build (d := d) (fun i j => deriv (fun r => (S.table r).entry (degree i) (degree j)) t)

theorem K_deriv (d : ℕ) (t : ℝ) :
    HasDerivAt (fun r => (S.table r).K d) (S.dK d t) t :=
  build_deriv (fun r i j => (S.table r).entry (degree i) (degree j))
    _ _ (fun i j => ((S.table_regular (degree i) (degree j)).differentiable_one t).hasDerivAt)

theorem K_cont (d : ℕ) : Continuous (S.dK d) :=
  build_cont _ (fun _ _ => (contDiff_one_iff_deriv.mp (S.table_regular _ _)).2)

def profile := channel S.w S.Z S.pos S.total

theorem error_zero (d : ℕ) :
    (fun t => (frame d).f ((S.table t).K d)) = S.profile.f := by
  funext t
  rw [Frame.f,S.first_fisher]
  rfl

def path (d : ℕ) : Path (frame d) where
  K t := (S.table t).K d
  dK := S.dK d
  deriv := S.K_deriv d
  dcont := S.K_cont d
  contra t := (S.table t).contraction d
  riccati t := S.coherent.riccati (S.K_deriv d t)
  pos t := (fisher_pos S.w S.Z S.pos S.total t).trans_eq (S.first_fisher d t).symm
  start := by simp_rw [S.first_fisher]; exact S.profile.left
  finish := by simp_rw [S.first_fisher]; exact S.profile.right
  integrable := by rw [S.error_zero]; exact profile_integrable S.profile

theorem averaging (d : ℕ) : (S.path d).Averaging :=
  S.coherent.averaging _ (fun _ => rfl)

theorem comparison (d : ℕ) {s c : ℝ} (hs : 0 ≤ s) (hc : 63 ≤ c) :
    exp (2*s) * splice c (exp (entropy S.w S.Z)) ≤
      splice c (exp ((S.path d).mass s)) := by
  have hi : (∫ t, (frame d).f ((S.path d).K t)) = entropy S.w S.Z := by
    change (∫ t, (frame d).f ((S.table t).K d)) = _
    rw [S.error_zero, profile_integral]
  rw [← hi]
  exact (S.path d).compare (S.averaging d) hs hc

theorem error_bound (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (S.path d).f s t ≤ exp (2*s) * S.profile.f t := by
  have h := ((S.table t).contraction d).error_bound (frame d) s
  rw [max_eq_left hs,congrFun (S.error_zero d) t] at h
  exact h

end Signal
end EntropySecondOrder
