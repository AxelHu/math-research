import CutOverlaps.DynamicFrequent

/-! The bill at a branch uses the direction chosen by that branch's
prefix. A prefix that ends at a block boundary fixes every price
already charged. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Components
variable {A ι : Type*} {a : ℕ} (g : ι → Word A a → ℝ) (u : Policy A ι a)

def bill (m : ℕ) (x : Path A) :=
  ∑ i ∈ range m, g (u i (block 0 (i*a) x)) (block (i*a) a x)

def branch (E : Set (Path A)) (m : ℕ) :=
  ∀ i : ℕ, i < m → ∀ x : Path A, ∃ T : Finset (Word A a),
    (∑ w ∈ T, tolerance (g (u i (block 0 (i*a) x)) w)) ≤ 1 ∧
    ∀ y ∈ E, block 0 (i*a) y = block 0 (i*a) x → block (i*a) a y ∈ T

theorem bill_equal {m : ℕ} {x y : Path A}
    (e : block 0 (m*a) y = block 0 (m*a) x) : bill g u m y = bill g u m x := by
  refine sum_congr rfl fun i hi => ?_
  have lt := mem_range.mp hi
  have fit : i*a+a ≤ m*a := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  rw [shorter_prefix (Nat.mul_le_mul_right a lt.le) e,inside_prefix fit e]

variable [MeasurableSpace A] (p : Process A) {E : Set (Path A)} {B : ℝ}

def toll (E : Set (Path A)) (m : ℕ) (B : ℝ) :=
  ∀ x : Path A, p.law.real (E ∩ cylinder 0 (block 0 (m*a) x)) ≤
    tolerance (B+bill g u m x)
theorem bill_terminal {m : ℕ} (paid : ∀ x ∈ E, B + bill g u m x ≤ information p (m*a) x) :
    toll g u p E m B := by
  intro x
  rcases (E ∩ cylinder 0 (block 0 (m*a) x)).eq_empty_or_nonempty with z|live
  · rw [z,measureReal_empty]
    exact (tolerance_pos _).le
  obtain ⟨y,hy,eq⟩ := live
  change block 0 (m*a) y = block 0 (m*a) x at eq
  have e := paid y hy
  rw [bill_equal g u eq,information,eq] at e
  apply (measureReal_mono Set.inter_subset_right).trans
  rcases (show 0 ≤ wordProb p (block 0 (m*a) x) from measureReal_nonneg).eq_or_lt with h|h
  · exact h.symm.le.trans (tolerance_pos _).le
  exact (Ball.order h (tolerance_pos (B + bill g u m x))).mp (by rw [Angles.bits_tolerance]; exact e)

theorem toll_step {i : ℕ} (x : Path A)
    (w : Word A a) (last : toll g u p E (i+1) B) :
    p.law.real (E ∩ cylinder 0 (block 0 (i*a) x) ∩ cylinder (i*a) w) ≤
      tolerance (B + bill g u i x) * tolerance (g (u i (block 0 (i*a) x)) w) := by
  rcases (E ∩ cylinder 0 (block 0 (i*a) x) ∩ cylinder (i*a) w).eq_empty_or_nonempty
      with z|live
  · rw [z,measureReal_empty]
    exact mul_nonneg (tolerance_pos _).le (tolerance_pos _).le
  obtain ⟨y,⟨_,hy⟩,hw⟩ := live
  change block 0 (i*a) y = block 0 (i*a) x at hy
  change block (i*a) a y = w at hw
  have le := last y
  rw [show bill g u (i+1) y = bill g u i y + g (u i (block 0 (i*a) y)) (block (i*a) a y)
      from sum_range_succ _ _,
    bill_equal g u hy,hy,hw,←add_assoc,Grid.tolerance_add] at le
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) le
  rintro z ⟨⟨hz,hx⟩,hv⟩
  exact ⟨hz,join_blocks ((show block 0 (i*a) z = _ from hx).trans hy.symm)
    ((show block (i*a) a z = _ from hv).trans hw.symm)⟩

theorem tree_mass [Nonempty A] {m : ℕ} (tree : branch g u E m)
    (paid : ∀ x ∈ E, B + bill g u m x ≤ information p (m*a) x) :
    p.law.real E ≤ tolerance B := by
  have step (i : ℕ) (hi : i < m) (last : toll g u p E (i+1) B) : toll g u p E i B := by
    intro x
    obtain ⟨T,cost,code⟩ := tree i hi x
    let S := E ∩ cylinder 0 (block 0 (i*a) x)
    have incl : S ⊆ ⋃ w ∈ T, S ∩ cylinder (i*a) w :=
      fun y hy => Set.mem_iUnion₂.mpr ⟨_,code y hy.1 hy.2,hy,rfl⟩
    refine (measureReal_mono incl (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
        ((sum_le_sum fun w _ => toll_step g u p x w last).trans ?_))
    rw [←mul_sum]
    exact mul_le_of_le_one_right (tolerance_pos _).le cost
  have low : toll g u p E 0 B := by
    have h (i : ℕ) (hi : i ≤ m) : toll g u p E (m-i) B := by
      induction i with
      | zero => exact bill_terminal g u p paid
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

end CutOverlaps.Dictionary.Past.Dynamic
