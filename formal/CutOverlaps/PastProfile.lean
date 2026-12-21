import CutOverlaps.PastKernel

/-! A single common error, fixed *before* choosing the projection,
on the actual path law with its entire past and an arbitrary bounded
label. Null sets for a fixed direction need not coincide. This makes
the statement independent of versions of conditional expectations. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet
open Filter StationaryCut
variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K} (r : ClockRange s) (norm : Layout.normalized s c)


abbrev complete (L : Path A → K → Fin 7) :=
  MeasurableSpace.comap
    (fun x => ((fun i : ℕ => block 0 i (MobiusOverlaps.Cuts.shift (-(i:ℤ)) x)),L x))
    inferInstance

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K] in
theorem complete_sub {L : Path A → K → Fin 7} (hL : Measurable L) :
    complete L ≤ (inferInstance : MeasurableSpace (Path A)) := by
  let old (x : Path A) := fun i : ℕ => block 0 i (MobiusOverlaps.Cuts.shift (-(i:ℤ)) x)
  have m : Measurable old := measurable_pi_lambda _ fun _ =>
    (measurable_block _ _).comp (measurable_shift _)
  exact (m.prodMk hL).comap_le

omit [Nonempty A] in
theorem history_known (i R : ℕ) (L : Path A → K → Fin 7)
    (w : Sample A K i R) :
    MeasurableSet[complete L] ((record i R L) ⁻¹' (label Prod.fst).atPoint w) := by
  let readPast (z : ((i : ℕ) → Word A i) × (K → Fin 7)) := (z.1 i,z.2)
  have mr : Measurable readPast := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact ⟨readPast ⁻¹' {w.1},mr (measurableSet_singleton _),rfl⟩

def observed (u : Mode K) (x : Path A) := view u (Natural.code r norm x)

theorem observed_meas (u : Mode K) : Measurable (observed r norm u) := by
  have h : Continuous (view u) := by
    unfold view project
    fun_prop
  exact h.measurable.comp (Natural.measurable r norm)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem observed_bound (u : Mode K) (x : Path A) : ‖observed r norm u x‖ ≤ 2 := by
  have h : ‖Natural.code r norm x‖ ≤ 1 := le_of_tendsto
    (Natural.tends r norm x).norm (Eventually.of_forall fun n => Layout.unit s c norm n x)
  have z := view_dist u (Natural.code r norm x) 0
  rw [view_zero,dist_zero_right,dist_zero_right] at z
  exact z.trans (mul_le_of_le_one_right (by norm_num) h)

def actualGrid (k : ℕ) (u : Mode K) := reading (observed r norm u) k
  (observed_meas r norm u) (observed_bound r norm u)

def commonLower (k : ℕ) (α δ : ℝ) (L : Path A → K → Fin 7) (e : Path A → ℝ) :=
  ∀ u : Mode K, ∀ᵐ x ∂p.law, α*k+2*δ*k ≤
    entropyAt (complete L) p.law (actualGrid r norm k u) x + bonus k δ u + e x

def profile (α δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ L : Path A → K → Fin 7, Measurable L → ∃ e : Path A → ℝ,
      Integrable e p.law ∧ (∀ᵐ x ∂p.law, 0 ≤ e x) ∧
      (∫ x, e x ∂p.law) ≤ ε*k ∧ commonLower p r norm k α δ L e

end CutOverlaps.Dictionary.Past
