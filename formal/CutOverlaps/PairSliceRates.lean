import CutOverlaps.PairSliceApprox
import CutOverlaps.PairSliceFinite

/-! True conditional grid surprise has the difference of the two
information rates at the same word clock. Each approximation asks
only for a finite reading of the conditioning value. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Phase.ScaleData
open Components Cells Information Angles Slice

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}
    (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

variable {Y J : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {g : A → Action Y} {t : Presentation g J} (e : ScaleData t p)

variable [CompactSpace Y] [BorelSpace Y] [Fintype J]

def sliceFee (s : Presentation f I) (t : Presentation g J) (p : Process A)
    (L : ℕ) : Path A → ℝ :=
  trueFee p.law t.point (s.coding.cell 0 L)

omit [Fintype J] in
theorem slice_lower {L : ℕ → ℕ} {a u : ℝ} (above : d.χ < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n)
    (lt : u < d.projected - e.projected) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, n*u ≤ sliceFee s t p (L n) x := by
  obtain ⟨v,lo,hi⟩ := exists_between lt
  obtain ⟨S,_,close⟩ := diagonal e.meas p.law (fun n => s.coding.cell 0 (L n))
    (fun _ => blank Y)
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/(v-u)))
  filter_upwards [d.finite_lower e above fine S hi,close] with x hl hc
  filter_upwards [hl,hc,big] with n hn h large
  unfold sliceFee
  linarith only [hn,(abs_le.mp h).2,(div_le_iff₀ (sub_pos.mpr lo)).mp large]

theorem slice_upper (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x)
    {L : ℕ → ℕ} {a u : ℝ} (below : a < d.χ)
    (coarse : ∀ᶠ n in atTop, (L n:ℝ) ≤ n*a)
    (lt : d.projected - e.projected < u) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, sliceFee s t p (L n) x ≤ n*u := by
  obtain ⟨v,lo,hi⟩ := exists_between lt
  let M := fun n : ℕ => ⌈n*(e.χ+1)⌉₊
  have fine : ∀ᶠ n : ℕ in atTop, n*(e.χ+1) ≤ M n :=
    Eventually.of_forall fun _ => Nat.le_ceil _
  choose R eq using fun n => t.grid_reading e.meas 0 (M n)
  obtain ⟨S,refines,close⟩ := diagonal e.meas p.law (fun n => s.coding.cell 0 (L n)) R
  have read (n) : ((S n).read e.meas).refines (t.coding.cell 0 (M n)) := by
    rw [←eq]
    exact read_refines e.meas (refines n)
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/(u-v)))
  have up := d.finite_upper e ψ mψ factor below coarse
    (lt_add_of_pos_right _ one_pos) fine S read lo
  filter_upwards [up,close] with x hl hc
  filter_upwards [hl,hc,big] with n hn h large
  unfold sliceFee
  linarith only [hn,(abs_le.mp h).1,(div_le_iff₀ (sub_pos.mpr hi)).mp large]


end CutOverlaps.Phase.ScaleData
