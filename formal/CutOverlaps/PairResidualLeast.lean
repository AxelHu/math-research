import CutOverlaps.PairResidualLattice
import CutOverlaps.PairResidualSubmodular
import CutOverlaps.PairMetricOriginal

/-! Every ordinary score has a least minimizing plane, including
when the ambient space is larger than the span of the attractor. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {V W T : Plane K}

def objective (s : A → RatioMark K) (c : A → Space K) (p : Process A) (T W : Plane K) :=
  (finrank ℝ W : ℝ) - (finrank ℝ T : ℝ) + rateOf (induced s c W) p / Natural.chi p s

theorem objective_submodular (positive : 0 < Natural.chi p s) (v : invariant s V)
    (w : invariant s W) :
    objective s c p T (V ⊓ W) + objective s c p T (V ⊔ W) ≤
      objective s c p T V + objective s c p T W := by
  have e : (finrank ℝ ↥(V ⊔ W) : ℝ) + finrank ℝ ↥(V ⊓ W) =
      (finrank ℝ V : ℝ) + finrank ℝ W := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq V W
  have h := div_le_div_of_nonneg_right (submodular_rate (c := c) p v w) positive.le
  rw [add_div,add_div] at h
  unfold objective
  linarith only [e,h]

theorem least_score (positive : 0 < Natural.chi p s) (T : Plane K) :
    ∃ V, T ≤ V ∧ invariant s V ∧ IsLeast (scores s c p T) (objective s c p T V) ∧
      ∀ W, T ≤ W → invariant s W → objective s c p T W = objective s c p T V → V ≤ W := by
  let D : Set (Plane K) := {V | T ≤ V ∧ invariant s V}
  let rank := fun V : Plane K => finrank ℝ V
  have live : D.Nonempty := ⟨⊤,le_top,inv_top⟩
  have meet : ∀ V ∈ D, ∀ W ∈ D, V ⊓ W ∈ D :=
    fun _ v _ w => ⟨le_inf v.1 w.1,inv_inf v.2 w.2⟩
  have join : ∀ V ∈ D, ∀ W ∈ D, V ⊔ W ∈ D :=
    fun _ v _ w => ⟨v.1.trans le_sup_left,inv_sup v.2 w.2⟩
  have low : BddBelow (objective s c p T '' D) := by
    refine ⟨0,?_⟩
    rintro _ ⟨W,w,rfl⟩
    have nn : 0 ≤ rateOf (induced s c W) p :=
      (antitone_rate p w.2 inv_top le_top).trans' (top_rate p s c).ge
    exact add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono w.1)))
      (div_nonneg nn positive.le)
  have rank_mono : StrictMono rank := fun _ _ h => Submodule.finrank_lt_finrank_of_lt h
  obtain ⟨V,v,least,below⟩ := least_minimizer rank rank_mono
    ⟨finrank ℝ (Space K),fun W _ => W.finrank_le⟩ live meet join
    (objective s c p T) low (fun _ h _ g => objective_submodular p positive h.2 g.2)
  refine ⟨V,v.1,v.2,?_,fun W le w => below W ⟨le,w⟩⟩
  exact ⟨⟨V,v.1,v.2,rfl⟩,by
    rintro _ ⟨W,le,w,rfl⟩
    exact least.2 (mem_image_of_mem _ (show W ∈ D from ⟨le,w⟩))⟩


end CutOverlaps.Dictionary.MetricCode
