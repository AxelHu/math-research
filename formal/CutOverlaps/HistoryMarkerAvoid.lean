import CutOverlaps.HistoryMarkerLimit
import DistinctPressure.DirectGreedy

/-! A finite word moves any prescribed finite-dimensional space
off any other one. The result works over any field and makes no
assumption about limiting charts or an invariant law on a Grassmannian. -/

noncomputable section
open Set Filter Topology Module DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (T : ι → V →ₗ[K] V) [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1)

include hp mass in
theorem unavoidable {E : Submodule K V} (finite : FiniteDimensional K E)
    (W : Submodule K V) (bad : ∀ w, ¬Disjoint E (visit T W w)) (n : ℕ) :
    1 ≤ term T p n W E := by
  induction n generalizing W with
  | zero =>
    have finite' : FiniteDimensional K (E ⊓ W : Submodule K V) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have ne : finrank K (E ⊓ W : Submodule K V) ≠ 0 :=
      fun eq => bad [] (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp eq))
    rw [term,intersectionRank]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  | succ n ih =>
    rw [term]
    refine mass.symm.trans_le (Finset.sum_le_sum fun i _ => ?_)
    refine le_mul_of_one_le_right (hp i).le (ih _ ?_)
    intro w
    have h := bad (w ++ [i])
    rw [visit_append] at h
    exact h

theorem avoid [Nonempty ι] (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    {W E : Submodule K V} (finite : FiniteDimensional K W) (test : FiniteDimensional K E) :
    ∃ w, Disjoint E (visit T W w) := by
  let q := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hq (i : ι) : 0 < q i := by unfold q; positivity
  have norm : ∑ i, q i = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨U,top,small⟩ := avoid_limit T q hq norm ht hf finite
  by_contra! bad
  apply not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)
  apply ge_of_tendsto (small E test)
  filter_upwards [show ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n from top (eventually_gt_atTop 0)]
    with n pos
  exact (mean_const 1 pos).symm.trans_le (mean_mono (unavoidable T q hq norm test W bad) n)

theorem independent [Nonempty ι] (ht : ∀ i, Function.Injective (T i))
    (hf : NoFiniteInvariant T) {W : Submodule K V} (finite : FiniteDimensional K W)
    (s : ℕ) : ∃ B : Fin s → List ι, (∀ i, B i ≠ []) ∧
      iSupIndep (fun i => visit T W (B i)) := by
  refine choose_independent_subspaces (visit T W) (· ≠ []) ?_ ?_ s
  · intro w
    induction w with
    | nil => exact finite
    | cons i w ih => rw [visit]; infer_instance
  intro E test
  let i : ι := Classical.arbitrary _
  obtain ⟨w,dis⟩ := avoid T ht hf (W := W.map (T i)) inferInstance test
  refine ⟨w ++ [i],by simp,?_⟩
  rw [visit_append]
  exact dis

end CutOverlaps.History.Markers
