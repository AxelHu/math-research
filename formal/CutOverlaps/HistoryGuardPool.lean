import CutOverlaps.HistoryGuardNarrow

/-! Invert slopes only, never translations. Thus every normalized
gap lies in the same finitely generated subring. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

def data (q : Sim.Frame A) : Set ℂ :=
  range q.a ∪ range (fun a => (q.a a)⁻¹) ∪ range q.b

theorem inverse (q : Sim.Frame A) (w : List A) :
    (lin q w)⁻¹ ∈ Subring.closure (data q) := by
  induction w with
  | nil => simp [lin_nil]
  | cons a w ih =>
    rw [lin_cons,mul_inv_rev]
    exact mul_mem ih (Subring.subset_closure (Or.inl (Or.inr ⟨a,rfl⟩)))

theorem digit_sum (q : Sim.Frame A) (w : List A) : shift q w ∈ Subring.closure (data q) := by
  induction w with
  | nil => simp [shift_nil]
  | cons a w ih =>
    rw [shift_cons]
    exact add_mem (mul_mem (Subring.subset_closure (Or.inl (Or.inl ⟨a,rfl⟩))) ih)
      (Subring.subset_closure (Or.inr ⟨a,rfl⟩))

theorem Bundle.inside (X : Bundle q) : X.fits (Subring.closure (data q) : Set ℂ) X.W := by
  intro w hw u _ _ _
  rw [gap,div_eq_mul_inv,mul_inv_rev,←X.same _ hw]
  exact mul_mem (sub_mem (digit_sum q w) (digit_sum q u))
    (mul_mem (inverse q X.guard) (inverse q w))

def Arithmetic : Prop :=
  ∀ T : Set ℂ, T.Finite → Places.Narrow (↑(Subring.closure T) : Set ℂ)

namespace Series
variable [Fintype A] [Nonempty A] (r : Series q s)

theorem separated (cut : Arithmetic) (z : List A) :
    ∃ k : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      ∃ H ⊆ r.W i, H.Nonempty ∧ (r.bundle t z i).fits ∅ H ∧
        ((r.W i).card : ℝ) ≤ ((r.n i:ℝ)+1)^k * H.card := by
  have finite : (data q).Finite :=
    ((finite_range _).union (finite_range _)).union (finite_range _)
  obtain ⟨k,step⟩ := r.narrow (cut _ finite) z
  refine ⟨k,?_⟩
  filter_upwards [step] with t e
  filter_upwards [e] with i h
  exact h _ (Finset.Subset.refl _) (r.live i) (r.bundle t z i).inside

end Series

end CutOverlaps.History.Sets.Guard
