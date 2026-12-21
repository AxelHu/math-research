import CutOverlaps.CrossingCharge

/-! The overshoot and deterministic letter position recover the
original relative start. Sum only once over each such pair. Results
for deterministic cuts are not invoked conditionally on a stop. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)


theorem count_once (H U V : ℕ) (back : ℕ → ℕ → ℕ)
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (nn : ∀ i d, 0 ≤ g i d)
    (cover : ∀ h < H, 0 < f h →
      ∃ i < U, ∃ d < V, back i d = h ∧ f h ≤ g i d) :
    (∑ h ∈ range H, f h) ≤ ∑ i ∈ range U, ∑ d ∈ range V, g i d := by
  let w (h i d) := if back i d = h then g i d else 0
  have z (h i d) : 0 ≤ w h i d := by unfold w; split <;> [exact nn _ _;exact le_rfl]
  have b (h) (hi : h ∈ range H) : f h ≤ ∑ i ∈ range U, ∑ d ∈ range V, w h i d := by
    by_cases pos : 0 < f h
    · obtain ⟨i,ui,d,vd,e,le⟩ := cover h (mem_range.mp hi) pos
      have u : f h ≤ w h i d := by unfold w; rw [if_pos e]; exact le
      exact (u.trans (single_le_sum (s := range V) (f := w h i)
        (fun _ _ => z _ _ _) (mem_range.mpr vd))).trans
        (single_le_sum (f := fun a => ∑ d ∈ range V, w h a d)
          (fun _ _ => sum_nonneg (fun _ _ => z _ _ _)) (mem_range.mpr ui))
    exact (not_lt.mp pos).trans (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => z _ _ _)))
  refine (sum_le_sum b).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  simp only [w,sum_ite_eq]
  split <;> [exact le_rfl;exact nn i d]

variable [Nonempty A] (j : Fin m) (P : Measure (Samples q)) [IsProbabilityMeasure P]
    (α : ℝ)

theorem crossing_account (norm : normalized s c) (H : ℕ) :
    Ledger.total P H (a.rowGap s c q θ k δ j P (a.crossingRow s c q j θ) α) ≤
      ∑ i ∈ range (a.len j+1), ∑ d ∈ range (⌈r.hi⌉₊+1),
        ((∫ x, a.cutLoss s c q j θ k δ P α i d x ∂P) + inverseFee K ⌈r.hi⌉₊) := by
  let D := ⌈r.hi⌉₊
  let f := a.rowGap s c q θ k δ j P (a.crossingRow s c q j θ) α
  let g i d x := a.cutLoss s c q j θ k δ P α i d x + inverseFee K D
  have int (i d) : (∫ x, g i d x ∂P) =
      (∫ x, a.cutLoss s c q j θ k δ P α i d x ∂P) + inverseFee K D := by
    unfold g
    rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
      probReal_univ,one_smul]
  change Ledger.total P H f ≤ ∑ i ∈ range (a.len j+1), ∑ d ∈ range (D+1),
    ((∫ x, a.cutLoss s c q j θ k δ P α i d x ∂P) + inverseFee K D)
  simp_rw [←int,Ledger.total,←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  have live : ∀ᵐ x ∂P, ∀ h, 0 < P.real ((a.screened s c q j θ h).atPoint x) :=
    ae_all_iff.mpr fun h => Kernel.live _ P
  filter_upwards [live] with x hx
  let J := a.tickAt s c q j.val x
  let back i d := a.rowLevel s c q j i x - d - J
  refine count_once H (a.len j+1) (D+1) back (fun h => f h x) (fun i d => g i d x)
    (fun _ _ => add_nonneg (shortfall_nn _ _ _ _ _) (abs_nonneg _)) ?_
  intro h _ pos
  have active : a.activeRow s c q k j h x := by
    by_contra bad
    simp only [f,rowGap,if_neg bad,lt_self_iff_false] at pos
  let i := a.crossing s c q j h x
  let t := a.localTime s c q j h x
  let d := a.rowLevel s c q j i x - t
  have align : a.rowLevel s c q j i x = t+d :=
    (Nat.add_sub_of_le (a.crossing_hit s c q j active)).symm
  have lim : d ≤ D := by
    have cap : a.rowLevel s c q j i x ≤ t+D := a.crossing_bound c q j r h x
    omega
  refine ⟨i,Nat.lt_succ_of_le (a.crossing_le s c q j h x),d,Nat.lt_succ_of_le lim,?_,?_⟩
  · change a.rowLevel s c q j i x - d - J = h
    rw [align,Nat.add_sub_cancel]
    exact Nat.add_sub_cancel_left _ _
  dsimp only [f,rowGap]
  rw [if_pos active]
  exact a.screen_charge s c q j θ k δ P α i d h x norm D lim rfl align (hx h)

end CutOverlaps.Dictionary.Layout
