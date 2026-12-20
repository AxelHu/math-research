import MobiusOverlaps.Mutual
import MobiusOverlaps.InformationTransfer

/-! On countable alphabets the reverse truncation is uniform
for a fixed number of cuts. Both the vanishing-event comparison
and the conditional information comparison are equivalences. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real
namespace MobiusOverlaps.Cuts.Process

variable {A ι X : Type*} [MeasurableSpace A] [Countable A] [MeasurableSpace X] (p : Process A)

theorem reverse_one (b : ι → ℤ) :
    Uniformly (fun i => joint p.law (b i)) (fun _ => p.law) := by
  intro η hη
  obtain ⟨D,hD,a⟩ := truncate p.reverse_cut hη
  refine ⟨D,hD,fun i => ?_⟩
  have h := a.map (measurable_shift (-(b i)))
  rwa [p.stationary,p.shift_joint] at h

theorem reverse_many (b : ι → ℕ → ℤ) (k : ℕ) :
    Uniformly (fun i => p.reference (b i) k) (fun _ => p.law) := by
  induction k with
  | zero => exact Uniformly.refl _
  | succ k ih =>
    have a := (ih.independent (fun _ => p.law)).map
      (fun i => measurable_splice (A := A) (b i k))
    exact a.trans (p.reverse_one (fun i => b i k))

attribute [local instance] markov_probability

theorem cut_event_iff (b : ι → ℕ → ℤ) (k : ℕ)
    (κ : ι → Kernel (Path A) X) [∀ i, IsMarkovKernel (κ i)]
    {E : ι → Set X} (meas : ∀ i, MeasurableSet (E i)) {l : Filter ι} :
    Tendsto (fun i => (p.law.bind (κ i)).real (E i)) l (𝓝 0) ↔
    Tendsto (fun i => ((p.reference (b i) k).bind (κ i)).real (E i)) l (𝓝 0) :=
  ⟨p.transfer_events b k κ meas,((p.reverse_many b k).kernel κ).tendsto_zero meas⟩

theorem cut_information_iff {U R Y : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, Nonempty (U n)]
    [∀ n, Fintype (R n)] [∀ n, MeasurableSpace (Y n)]
    (b : ℕ → ℕ → ℤ) (k : ℕ) (κ : ℕ → Kernel (Path A) X) [∀ n, IsMarkovKernel (κ n)]
    (u : ∀ n, Readout X (U n)) (z : ∀ n, Observation X (Y n)) (r : ∀ n, Readout X (R n))
    {C : ℝ} (hc : 0 ≤ C)
    (size : ∀ᶠ n in atTop, (Fintype.card (U n) : ℝ) ≤ (2:ℝ)^(C*n)) :
    Negligible (fun n => (z n).cmi (u n) (r n) (p.law.bind (κ n))) ↔
    Negligible (fun n => (z n).cmi (u n) (r n) ((p.reference (b n) k).bind (κ n))) := by
  refine ⟨p.cut_information b k κ u z r hc size,?_⟩
  exact ((p.reverse_many b k).kernel κ).observation_information u z r
    (mul_nonneg hc (log_nonneg (by norm_num : (1:ℝ) ≤ 2))) (by
      filter_upwards [size] with n hn
      refine (log_le_log (Table.width_pos (U n)) hn).trans_eq ?_
      rw [log_rpow (by norm_num)]
      ring)

end MobiusOverlaps.Cuts.Process
