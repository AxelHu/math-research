import CutOverlaps.FactorCapture

/-! Pointwise entropy is charged to the block code,
the entropy tolerance and the two mask terms. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine.Query
open Lags

variable {A E G L Ω X : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype Ω] [MeasurableSpace X] [AddCommMonoid E]
    [PseudoMetricSpace E] [Fintype G] {p : Process A} {e : Experiment p Ω X}
    {g : Gauge E} {f : A → AddMonoid.End E} {c : A → E} {τ : A → ℝ}
    {N m b t : ℕ} {q : Schedule Ω N (t*b) m} (d : Query e g f c τ b t q)
    {ε C : ℝ} (u : Panel g (dictionary f c b t) (t*b) ε C)

theorem pointwise (a : Grids g G L) (hp : p.Positive) (pos : 0 ≤ C) (v : Ω) :
    ∀ᵐ z ∂e.law v, income q d.draw v z ≤ d.quote v z +
      ((m:ℝ)*(ε*((t*b:ℕ):ℝ)) + C*(2*escape q e g τ d.draw v z + d.paid u v z)) := by
  filter_upwards [d.valid v] with z ok
  refine (sum_le_sum fun i hi => prior u a hp pos
    (d.source v z i) (ok i hi) (level e τ v i z)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,q.size,nsmul_eq_mul,←mul_sum,
    sum_add_distrib,←mul_sum]
  rfl

theorem given (a : Grids g G L) (hp : p.Positive) (pos : 0 ≤ C) (v : Ω) :
    (∫ z, income q d.draw v z ∂e.law v) ≤ (m:ℝ)*entropyOf p (record f b t) +
      ((m:ℝ)*(ε*((t*b:ℕ):ℝ)) +
        C*(2*(∫ z, escape q e g τ d.draw v z ∂e.law v) +
          e.value (rows u) τ v (q.starts v))) := by
  letI := e.prob v
  have qb := d.quoted v
  have caps := d.captured u v
  have out : Integrable (escape q e g τ d.draw v) (e.law v) := d.spend v
  have both : Integrable (fun z =>
      2*escape q e g τ d.draw v z + d.paid u v z) (e.law v) :=
    ((d.spend v).const_mul 2).add caps.1
  have flat := integrable_const ((m:ℝ)*(ε*((t*b:ℕ):ℝ))) (μ := e.law v)
  have right := qb.1.add (flat.add (both.const_mul C))
  refine le_trans (integral_mono_ae (d.receive v) right (d.pointwise u a hp pos v)) ?_
  rw [integral_add' qb.1 (flat.add (both.const_mul C)),integral_add' flat (both.const_mul C)]
  rw [qb.2,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add (out.const_mul 2) caps.1,integral_const_mul,caps.2]

end CutOverlaps.Dictionary.Affine.Query
