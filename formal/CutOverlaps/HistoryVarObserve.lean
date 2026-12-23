import CutOverlaps.HistoryVarLaw

/-! Two distinct lines determine the whole map. In particular the
exact entropy rate on the whole plane is at most the sum of the
rates observed modulo the two lines. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

def affine (a : A → ℝ) (b : A → ℂ) (i : A) : Function.End ℂ :=
  fun z => a i • z + b i

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem through (a : A → ℝ) (b : A → ℂ) (V : Submodule ℝ ℂ)
    (n : ℕ) (w : Path A) (z : ℂ) :
    multiply (onQuotient a b V) n w (V.mkQ z) =
      V.mkQ (multiply (affine a b) n w z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change multiply (onQuotient a b V) n w (a (w n) • V.mkQ z + V.mkQ (b (w n))) = _
    rw [← map_smul,←map_add,ih]
    rfl

theorem observe (a : A → ℝ) (b : A → ℂ) (V : Submodule ℝ ℂ)
    (n : ℕ) (w v : Path A) :
    v ∈ (productLabel (onQuotient a b V) n).atPoint w ↔
      ∀ z, multiply (affine a b) n v z - multiply (affine a b) n w z ∈ V := by
  rw [product_eq]
  constructor
  · intro eq z
    have h := congrFun eq (V.mkQ z)
    rwa [through,through,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at h
  intro h
  funext z
  obtain ⟨x,rfl⟩ := V.mkQ_surjective z
  rw [through,through,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  exact h x

namespace Law

variable (p : Law A) (a : A → ℝ) (b : A → ℂ)

theorem recover (h : V ⊓ U = ⊥) :
    p.rate (onQuotient a b ⊥) ≤ p.rate (onQuotient a b V) + p.rate (onQuotient a b U) := by
  apply le_of_tendsto_of_tendsto' (p.limit _)
    ((p.limit (onQuotient a b V)).add (p.limit (onQuotient a b U)))
  intro n
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (H_pair _ _)
  apply H_mono
  intro w v e
  rw [observe]
  intro z
  rw [←h]
  exact ⟨(observe a b V n w v).mp e.1 z,(observe a b U n w v).mp e.2 z⟩

theorem plane : p.rate (onQuotient a b ⊤) = 0 := by
  refine le_antisymm ((p.rate_le _ (show 0 < 1 by decide)).trans ?_) (p.rate_nn _)
  have eq : productLabel (onQuotient a b ⊤) 1 = blank (Path A) := by
    apply Cells.ext
    intro w
    rw [blank_at]
    exact eq_univ_of_forall fun v => (observe _ _ _ _ _ _).mpr fun _ => Submodule.mem_top
  rw [cost,eq,H]
  simp [entropy,Cells.score,pair_unit]

theorem score_plane : p.score a b ⊤ = 2 := by
  rw [score,p.plane,finrank_top,Complex.finrank_real_complex]
  norm_num

end Law

end CutOverlaps.History.Sets.Variation
