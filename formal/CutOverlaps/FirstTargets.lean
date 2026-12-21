import CutOverlaps.FirstEstimate

/-! The first tests may use a different finite list of cuts
and selection event for each desired target. The measurable
events need only have a common positive lower bound on mass
within each such family. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Components Phase

universe uX

variable {A I X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {θ S : ℝ} {D : ℕ} {V : ℕ → Cells (Path A)} {s : Presentation f I}

def Tests (ι : Type*) (p : Process A) (s : Presentation f I) (θ : ℝ)
    (V : ℕ → Cells (Path A)) : Prop :=
  ∃ (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A)) (δ ε : ℝ),
    0 < δ ∧ (∀ j, MeasurableSet (R j)) ∧
    (∀ j, δ ≤ (p.reference (b j) k).real (R j)) ∧ 0 < ε ∧
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ e : Ends p (selected p b k R) ε η, Reports.{uX,_,_,_,_} s θ e V

variable {ι : Type*}

theorem Tests.control (h : Tests ι p s θ V)
    (product : ∀ n, (productLabel f n).refines (V n))
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (reports : OrdinaryReports f p S) :
    Tendsto (excess (fun n => entropyOf p (V n)) S) atTop (𝓝 0) := by
  obtain ⟨b,k,R,δ,ε,hδ,hm,mass,hε,tests⟩ := h
  letI := selected_probability p b k R hδ mass
  exact from_tests (selected_ac p b k R hδ hm mass) hε product d good reports tests

theorem Tests.exact_rate (h : Tests ι p s θ (productLabel f))
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (reports : OrdinaryReports f p S) : rateOf f p ≤ S := by
  have decay := h.control (fun _ _ => Set.Subset.rfl) d good reports
  have lim := decay.const_add S
  rw [add_zero] at lim
  apply le_of_tendsto_of_tendsto (rate_limit f p) lim
  exact Eventually.of_forall fun n => by
    have b := le_max_right 0 (entropyOf p (productLabel f n) / (n:ℝ) - S)
    change _ ≤ S + max 0 (entropyOf p (productLabel f n) / (n:ℝ) - S)
    linarith only [b]

def target (f : A → Action X) (a n : ℕ) := report f n (tolerance (magnitude (a*n)))

theorem target_product (f : A → Action X) (a n : ℕ) :
    (productLabel f n).refines (target f a n) :=
  resolves _ _ (tolerance_pos _).le

theorem target_accurate (f : A → Action X) (a n : ℕ) :
    Accurate f n (target f a n) (tolerance (magnitude (a*n))) :=
  fun _ _ h => report_close (tolerance_pos _).le h

theorem target_apart (f : A → Action X) (a n : ℕ) :
    Apart f n (target f a n) (cutoff A n (tolerance (magnitude (a*n)))) :=
  fun _ _ h => (report_apart h).le

end CutOverlaps.First
