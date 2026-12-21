import CutOverlaps.ChainDiameter
import CutOverlaps.Products

/-! Component partitions of real products in a metric monoid.
The edge threshold is the requested diameter divided by the
number of spellings, including all spellings of repeated products. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A M : Type*} [Monoid M] [MetricSpace M] [Fintype A] [Nonempty A]

def point (f : A → M) (n : ℕ) (w : Word A n) := multiply f n (extend w)

omit [MetricSpace M] [Fintype A] in
theorem point_eq (f : A → M) (n : ℕ) (x : Path A) :
    point f n (block 0 n x) = multiply f n x :=
  multiply_depends f n (read_extend _)

def cutoff (A : Type*) [Fintype A] (n : ℕ) (ε : ℝ) :=
  ε / (Fintype.card (Word A n) : ℝ)

omit [Nonempty A] in
theorem cutoff_eq (n : ℕ) (ε : ℝ) :
    cutoff A n ε = ε / (Fintype.card A : ℝ)^n := by
  simp [cutoff,Word]

def label (f : A → M) (n : ℕ) (ε : ℝ) :=
  cluster (point f n) (cutoff A n ε)

variable {f : A → M} {n : ℕ} {ε ε' : ℝ}

theorem same_close {u v : Word A n} (nn : 0 ≤ ε) (h : label f n ε u = label f n ε v) :
    dist (point f n u) (point f n v) ≤ ε := by
  have pos : 0 < (Fintype.card (Word A n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have b := bounded (show 0 ≤ cutoff A n ε from div_nonneg nn pos.le) h
  rwa [cutoff,mul_div_cancel₀ _ pos.ne'] at b

theorem close_same {u v : Word A n}
    (h : dist (point f n u) (point f n v) ≤ cutoff A n ε) :
    label f n ε u = label f n ε v := linked h

theorem refine_label {u v : Word A n} (sm : ε ≤ ε') (h : label f n ε u = label f n ε v) :
    label f n ε' u = label f n ε' v :=
  nested (div_le_div_of_nonneg_right sm (Nat.cast_nonneg _)) h

theorem exact_labels (f : A → M) (n : ℕ) {e : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ e i) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ u v, label f n (e i) u = label f n (e i) v → point f n u = point f n v := by
  refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
  by_cases h : point f n u = point f n v
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [he.eventually (gt_mem_nhds (dist_pos.mpr h))] with i small hlabel
  exact False.elim (small.not_ge (same_close (nn i) hlabel))

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def report (f : A → M) (n : ℕ) (ε : ℝ) : Cells (Path A) :=
  Cells.byLabel (fun x => label f n ε (block 0 n x))
    (fun y => prefix_measurable (fun w => label f n ε w = y))
    ((finite_range (label f n ε)).subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _))

variable {x y : Path A}

theorem report_close (nn : 0 ≤ ε) (h : x ∈ (report f n ε).atPoint y) :
    dist (multiply f n x) (multiply f n y) ≤ ε := by
  rw [←point_eq,←point_eq f n y]
  exact same_close nn h

theorem report_link (h : dist (multiply f n x) (multiply f n y) ≤ cutoff A n ε) :
    x ∈ (report f n ε).atPoint y := by
  rw [←point_eq,←point_eq f n y] at h
  exact close_same h

theorem report_apart (h : x ∉ (report f n ε).atPoint y) :
    cutoff A n ε < dist (multiply f n x) (multiply f n y) :=
  lt_of_not_ge fun u => h (report_link u)

theorem resolves (f : A → M) (n : ℕ) (nn : 0 ≤ ε) :
    (productLabel f n).refines (report f n ε) := by
  intro x y h
  apply report_link
  rw [(product_eq _ _ _ _).mp h,dist_self]
  exact div_nonneg nn (Nat.cast_nonneg _)

theorem terminal (f : A → M) (n : ℕ) {e : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ e i) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ i in atTop, report f n (e i) = productLabel f n := by
  filter_upwards [exact_labels f n nn he] with i hi
  apply Cells.ext
  intro x
  ext y
  refine ⟨fun h => (product_eq _ _ _ _).mpr ?_,fun h => resolves f n (nn i) x h⟩
  rw [←point_eq,←point_eq f n x]
  exact hi _ _ h

end CutOverlaps.Components
