import CutOverlaps.SignalAC

/-! All information estimates can be made for the original law.
Each site may then be sampled under a different, uniformly
absolutely continuous law sharing the spelling probabilities. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Signal
open Components Grid Phase

variable {A M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Monoid M] [MetricSpace M]
    {f : A → M} {p : Process A} {S : ℝ}

def Source (f : A → M) (p : Process A) (S : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ η : ℝ, 0 < η →
    ∃ (m : ℕ) (a β : ℝ) (q : ∀ n, Copies p.law (words A n) (Fin m))
      (O : ℕ → Fin m → Cells (Path A)) (R : ℕ → Cells (Path A)),
    0 < a ∧ 0 < β ∧
    (∀ i, FamilyAC p.law (fun n => (q n).site i)) ∧
    (∀ i, Tendsto (fun n => Cells.cmi p.law (words A n) (O n i) (R n) / n) atTop (𝓝 0)) ∧
    ∀ᶠ n : ℕ in atTop, ∃ s : ℝ,
      (words A n).refines (R n) ∧ 0 ≤ s ∧ s ≤ 1 ∧ Accurate f n (R n) s ∧
      entropyOf p (R n) ≤ (S+η)*n ∧
      (q n).Stages (O n) (R n) (multiply f n) s (period (L*n))
        (tolerance (a*n)) β (tolerance (a*n))

variable [Nonempty A]

theorem Source.protocol (h : Source f p S) : Protocol f p S := by
  intro L hl η pos
  obtain ⟨m,a,β,q,O,R,ha,hb,ac,cheap,tables⟩ := h L hl η pos
  let err (n : ℕ) (i : Fin m) :=
    Cells.cmi ((q n).site i) (words A n) (O n i) (R n) / n
  have lim (i : Fin m) : Tendsto (fun n => err n i) atTop (𝓝 0) :=
    transfer (ac i) (cheap i)
  refine ⟨m,a,β,fun n => ∑ i, err n i,ha,hb,?_,?_⟩
  · simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun i _ => lim i)
  filter_upwards [tables,eventually_gt_atTop 0] with n ready hn
  obtain ⟨s,ref,nn,le,precise,cost,tests⟩ := ready
  refine ⟨q n,O n,R n,s,ref,nn,le,precise,cost,?_,tests⟩
  unfold err
  rw [←Finset.sum_div,div_mul_cancel₀ _ (by positivity)]

theorem Source.ordinary (h : Source f p S) : OrdinaryReports f p S :=
  h.protocol.ordinary

end CutOverlaps.Signal
