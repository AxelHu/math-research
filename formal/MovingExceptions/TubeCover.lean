import MovingExceptions.TubeSteps
import MovingExceptions.Adaptive
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The intersection of n strips lies in at most m^n tubes of
codimension n. Their directions are identical, and one inverse
separation factor per row suffices even for skew coordinates. -/
noncomputable section
namespace MovingExceptions.Strips

open Module Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {B p r t : ℝ}

def tube (A : AffineSubspace ℝ E) (t : ℝ) : Set E :=
  {x | infDist x (A : Set E) ≤ t}

/-- Here r is a half-width in the value space and t is the required
radius in the parameter space. The m^n parallel planes may be used
for all points at once. -/
theorem cover (hn : 0 < n) (R : Fin n → E →L[ℝ] ℝ) (c : Fin n → ℝ)
    (h : Separated R p) (hp : 0 < p) (ht : 0 < t) (hb : 0 ≤ B)
    (hf : ∀ i, ‖R i‖ ≤ B) (hm : n * (B * t + r) < (m:ℝ) * (p*t)) :
    ∃ A : (Fin n → Fin m) → AffineSubspace ℝ E,
      (∀ a, (A a : Set E).Nonempty ∧ (A a).direction = (Rows R).ker) ∧
      {x | ∀ i, |R i x - c i| ≤ r} ⊆ ⋃ a, tube (A a) t := by
  let s := t / n
  let L := B * t + r
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < s := div_pos ht hn'
  have hn_s : (n:ℝ) * s = t := mul_div_cancel₀ _ hn'.ne'
  have hm' : L < (m:ℝ) * (p*s) := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    calc
      _ < (m:ℝ) * (p*t) := hm
      _ = _ := by rw [← hn_s]; ring
  choose z hz using (h.onto hp)
  let a₀ (a : Fin n → Fin m) := z (levels c L (p*s) a)
  refine ⟨fun a => AffineSubspace.mk' (a₀ a) (Rows R).ker,?_,?_⟩
  · exact fun _ => ⟨AffineSubspace.mk'_nonempty _ _, AffineSubspace.direction_mk' _ _⟩
  intro x hx
  obtain ⟨a,y,hy,hd⟩ := round_rows R c x h hp hs hb hf hx (by rw [hn_s]) hm'
  refine Set.mem_iUnion.mpr ⟨a,?_⟩
  have hym : y ∈ AffineSubspace.mk' (a₀ a) (Rows R).ker := by
    rw [AffineSubspace.mem_mk',LinearMap.mem_ker]
    change Rows R (y - z (levels c L (p*s) a)) = _
    rw [map_sub,hy,hz,sub_self]
  exact (infDist_le_dist_of_mem hym).trans (hd.trans_eq hn_s)

variable [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

def Flat (μ : Measure E) (n : ℕ) (t δ : ℝ) : Prop :=
  ∀ A : AffineSubspace ℝ E, (A : Set E).Nonempty →
    finrank ℝ A.direction = finrank ℝ E - n → μ.real (tube A t) ≤ δ

theorem mass [FiniteDimensional ℝ E] {δ : ℝ} (hμ : Flat μ n t δ) (hn : 0 < n)
    (R : Fin n → E →L[ℝ] ℝ) (c : Fin n → ℝ)
    (h : Separated R p) (hp : 0 < p) (ht : 0 < t) (hb : 0 ≤ B)
    (hf : ∀ i, ‖R i‖ ≤ B) (hm : n * (B * t + r) < (m:ℝ) * (p*t))
    {S : Set E} (hx : ∀ x ∈ S, ∀ i, |R i x - c i| ≤ r) :
    μ.real S ≤ (m:ℝ)^n * δ := by
  obtain ⟨A,hA,hsub⟩ := cover hn R c h hp ht hb hf hm
  calc
    _ ≤ μ.real (⋃ a, tube (A a) t) := measureReal_mono fun x hxs => hsub (hx x hxs)
    _ ≤ ∑ a, μ.real (tube (A a) t) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : (Fin n → Fin m), δ := by
      refine Finset.sum_le_sum (fun a _ => hμ _ (hA a).1 ?_)
      rw [(hA a).2,h.dim hp]
    _ = _ := by simp

end MovingExceptions.Strips
