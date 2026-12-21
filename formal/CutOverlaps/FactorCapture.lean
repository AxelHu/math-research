import CutOverlaps.FactorBill

/-! Recover the actual delayed score by testing the
posterior against the translated mask. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

variable {A E Ω X : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype Ω] [MeasurableSpace X] [AddCommMonoid E]
    {p : Process A} {e : Experiment p Ω X} {g : Gauge E}
    {f : A → AddMonoid.End E} {c : A → E} {τ : A → ℝ} {N m b t : ℕ}
    {q : Schedule Ω N (t*b) m} (d : Query e g f c τ b t q)
    {ε C : ℝ} (u : Panel g (dictionary f c b t) (t*b) ε C)

omit [MeasurableSingletonClass A] [Fintype Ω] in
theorem actual (v : Ω) (z : X) (i : ℕ) :
    cost u (seen e (t*b) v i z) (level e τ v i z) =
      ∑ h ∈ e.levels v z, (rows u).row τ (e.path v z) i h := by
  have inj : Set.InjOn (fun h => h-tick τ (e.path v z) i) (e.levels v z : Set ℤ) :=
    fun _ _ _ _ eq => sub_left_inj.mp eq
  rw [cost,level,translated,sum_image inj]
  rfl

namespace Query

def payment (v : Ω) (i : ℕ) (z : X) :=
  (d.source v z i).mean (fun w => cost u w (level e τ v i z))

def paid (v : Ω) (z : X) := ∑ i ∈ q.starts v, d.payment u v i z

theorem captured (v : Ω) : Integrable (d.paid u v) (e.law v) ∧
    (∫ z, d.paid u v z ∂e.law v) = e.value (rows u) τ v (q.starts v) := by
  letI := e.prob v
  let F (i) (z) := cost u (seen e (t*b) v i z) (level e τ v i z)
  have test (i) (hi : i ∈ q.starts v) :=
    (d.conditional v i hi).test (seen_measurable e (t*b) v i) (cost u) (bounded u)
  have a (i) (hi : i ∈ q.starts v) :
      Integrable (d.payment u v i) (e.law v) := (test i hi).1
  have b' (i) (hi : i ∈ q.starts v) : Integrable (F i) (e.law v) := (test i hi).2.1
  refine ⟨integrable_finset_sum _ a,?_⟩
  unfold paid
  rw [integral_finset_sum _ a]
  refine Eq.trans (b := ∑ i ∈ q.starts v, ∫ z, F i z ∂e.law v)
    (sum_congr rfl fun i hi => (test i hi).2.2) ?_
  rw [←integral_finset_sum _ b',Experiment.value]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  change (∑ i ∈ q.starts v, F i z) = Lags.score (Profile.row (rows u) τ (e.path v z))
    (q.starts v) (e.levels v z)
  rw [Lags.score,sum_comm]
  exact sum_congr rfl fun i _ => actual u v z i

end Query
end CutOverlaps.Dictionary.Affine
