import CutOverlaps.PastTree

/-! Counting back from the leaves in a finite prefix tree.
No lower bound on individual cylinder probabilities is needed. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Components Finset
variable {A : Type*} {a : ℕ} (g : Word A a → ℝ)
variable [MeasurableSpace A] (p : Process A) {E : Set (Path A)} {B : ℝ}

theorem toll_step {i : ℕ} (x : Path A)
    (w : Word A a) (last : toll g p E (i+1) B) :
    p.law.real (E ∩ cylinder 0 (block 0 (i*a) x) ∩ cylinder (i*a) w) ≤
      tolerance (B + bill g i x) * tolerance (g w) := by
  rcases (E ∩ cylinder 0 (block 0 (i*a) x) ∩ cylinder (i*a) w).eq_empty_or_nonempty
      with z|live
  · rw [z,measureReal_empty]
    exact mul_nonneg (tolerance_pos _).le (tolerance_pos _).le
  obtain ⟨y,⟨_,hy⟩,hw⟩ := live
  change block 0 (i*a) y = block 0 (i*a) x at hy
  change block (i*a) a y = w at hw
  have le := last y
  rw [show bill g (i+1) y = bill g i y + g (block (i*a) a y) from sum_range_succ _ _,
    bill_equal g hy,hw,←add_assoc,Grid.tolerance_add] at le
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) le
  rintro z ⟨⟨hz,hx⟩,hv⟩
  exact ⟨hz,join_blocks ((show block 0 (i*a) z = _ from hx).trans hy.symm)
    ((show block (i*a) a z = _ from hv).trans hw.symm)⟩

theorem tree_mass [Nonempty A] {m : ℕ} (tree : branch g E m)
    (paid : ∀ x ∈ E, B + bill g m x ≤ information p (m*a) x) :
    p.law.real E ≤ tolerance B := by
  have step (i : ℕ) (hi : i < m) (last : toll g p E (i+1) B) : toll g p E i B := by
    intro x
    obtain ⟨T,cost,code⟩ := tree i hi x
    let S := E ∩ cylinder 0 (block 0 (i*a) x)
    have incl : S ⊆ ⋃ w ∈ T, S ∩ cylinder (i*a) w :=
      fun y hy => Set.mem_iUnion₂.mpr ⟨_,code y hy.1 hy.2,hy,rfl⟩
    refine (measureReal_mono incl (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
        ((sum_le_sum fun w _ => toll_step g p x w last).trans ?_))
    rw [←mul_sum]
    exact mul_le_of_le_one_right (tolerance_pos _).le cost
  have low : toll g p E 0 B := by
    have h (i : ℕ) (hi : i ≤ m) : toll g p E (m-i) B := by
      induction i with
      | zero => exact bill_terminal g p paid
      | succ i ih =>
        refine step _ (by omega) ?_
        rw [show m-(i+1)+1 = m-i by omega]
        exact ih (by omega)
    simpa using h m le_rfl
  let x : Path A := Classical.ofNonempty
  have est := low x
  have e : cylinder 0 (block 0 (0*a) x) = Set.univ := by
    rw [zero_mul]
    exact Set.eq_univ_of_forall fun y => funext fun i => Fin.elim0 i
  simpa only [e,Set.inter_univ,bill,range_zero,sum_empty,add_zero] using est

end CutOverlaps.Dictionary.Past
