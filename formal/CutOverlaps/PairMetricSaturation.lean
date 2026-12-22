import CutOverlaps.PairMetricRelative
import CutOverlaps.QuotientImage

/-! Maximal full dimension loss above an arbitrary invariant plane T.
The resulting image law has strict gaps for every nonzero invariant
subspace, even when regarded as a measure in the original space. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {T V W : Plane K}

def saturated (T V : Plane K) :=
  T ≤ V ∧ invariant s V ∧ dim r (normalized norm T) p =
    (finrank ℝ V : ℝ) - (finrank ℝ T : ℝ) + dim r (normalized norm V) p

def strictAbove (V : Plane K) :=
  ∀ W, V < W → invariant s W → dim r (normalized norm V) p <
    (finrank ℝ W : ℝ) - (finrank ℝ V : ℝ) + dim r (normalized norm W) p

theorem maximal (t : invariant s T) :
    ∃ V, saturated r norm p T V ∧ strictAbove r norm p V := by
  let S : Set ℕ := {n | ∃ V, saturated r norm p T V ∧ finrank ℝ V = n}
  have seed : saturated r norm p T T := ⟨le_rfl,t,by rw [sub_self,zero_add]⟩
  have live : S.Nonempty := ⟨_,T,seed,rfl⟩
  have bound : BddAbove S := by
    refine ⟨finrank ℝ (Space K),?_⟩
    rintro _ ⟨V,_,rfl⟩
    exact V.finrank_le
  obtain ⟨V,h,e⟩ := Nat.sSup_mem live bound
  refine ⟨V,h,fun W lt w => ?_⟩
  refine (loss_relative r norm p lt.le h.2.1 w).lt_of_ne fun eq => ?_
  have sat : saturated r norm p T W :=
    ⟨h.1.trans lt.le,w,by linarith only [h.2.2,eq]⟩
  have mem : finrank ℝ W ∈ S := ⟨W,sat,rfl⟩
  exact (Submodule.finrank_lt_finrank_of_lt lt).not_ge ((le_csSup bound mem).trans_eq e.symm)

theorem rank_sum (V W : Plane K) :
    (finrank ℝ ↥(V ⊔ W) : ℝ) ≤ (finrank ℝ V : ℝ) + (finrank ℝ W : ℝ) := by
  exact_mod_cast (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq V W)

theorem strict_loss (v : invariant s V) (high : strictAbove r norm p V)
    (w : invariant s W) (nz : W ≠ ⊥) :
    dim r (normalized norm V) p <
      (finrank ℝ W : ℝ) + dim r (normalized (normalized norm V) W) p := by
  by_cases incl : W ≤ V
  · rw [dim_nested r norm p incl]
    have pos : 0 < finrank ℝ W :=
      finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr nz)
    exact lt_add_of_pos_left _ (by exact_mod_cast pos)
  have lt : V < V ⊔ W := lt_of_le_not_ge le_sup_left (fun h => incl (le_sup_right.trans h))
  have strict := high _ lt (inv_sup v w)
  linarith only [strict,rank_sum V W,dim_sup r norm p v w]

theorem strict (v : invariant s V) (high : strictAbove r norm p V) :
    imageGap (Natural.image r (normalized norm V) p) s (dim r (normalized norm V) p) :=
  fun _ nz inv => ⟨_,strict_loss r norm p v high inv nz,
    (projected_dim r (normalized norm V) p inv).pointwise⟩


end CutOverlaps.Dictionary.MetricCode
