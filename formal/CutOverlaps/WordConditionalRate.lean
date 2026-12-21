import CutOverlaps.WordDefect

/-! Conditional natural-cell entropy per letter for a stationary source.
The clock and the linear part are kept together. No loss involving
the entropy rate of the orthogonal product has to be assumed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped Classical
namespace CutOverlaps.Dictionary.Natural
open Transfer Cells

variable {A K : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem scalar_entropy (X : Cells (Path A)) :
    entropy p.law Set.univ X (blank _) = entropyOf p X := by
  have e : blank (Path A) = trivialCells A := Cells.ext fun _ => blank_at _
  rw [e]
  rfl

theorem nonnegative_defect (n : ℕ) : 0 ≤ defect s c p n := by
  rw [defect,←scalar_entropy,conditioned,defect_formula p.law (spelling s c n)]
  exact add_nonneg (entropy_nonneg _ MeasurableSet.univ _ _)
    (entropy_nonneg _ MeasurableSet.univ _ _)

def gross (n : ℕ) := defect s c p n + 2*allowance K

theorem gross_subadd (norm : Layout.normalized s c) : Subadditive (gross s c p) := by
  intro a b
  have y := spelling s c b
  let B := fun X : Cells (Path A) => X.pull (shift a) (measurable_shift _)
  have ry : (B (words A b)).refines
      ((B (productLabel s b)).pair (B (word s c b))) :=
    fun x z e => y (shift a x) (show shift a z ∈ (words A b).atPoint (shift a x) from e)
  have w : ((words A a).pair (B (words A b))).refines (words A (a+b)) := by
    intro x z e
    have d : block 0 b (shift a z) = block 0 b (shift a x) := e.2
    have eq (u : Path A) : block 0 b (shift a u) = block a b u := by
      funext i
      simp [block,shift,add_comm]
    rw [eq,eq] at d
    exact Layout.join e.1 d
  have bill := joint_defect p.law (spelling s c a) ry (product_concat s a b) w
    (prefix_bill s c p norm a b) (suffix_bill s c p a b)
  have spent : entropy p.law Set.univ (B (word s c b)) (B (productLabel s b)) =
      conditioned s c p b :=
    pull_entropy (shift_preserving p a) _ _
  rw [spent,scalar_entropy,scalar_entropy,scalar_entropy] at bill
  have shifted : entropyOf p (B (words A b)) = entropyOf p (words A b) :=
    entropy_shift p (words A b) a
  rw [shifted] at bill
  unfold gross defect conditioned
  unfold conditioned at bill
  linarith only [bill]

theorem exists_limit (norm : Layout.normalized s c) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => conditioned s c p n / n) atTop (𝓝 h) := by
  have pos : 0 ≤ allowance K := by
    have op : (1:ℝ) ≤ options K (tolerance K) := by
      have h : 0 < options K (tolerance K) := by unfold options; positivity
      exact_mod_cast h
    exact bits_nonneg (by positivity) (one_div_le_one_div_of_le zero_lt_one op |>.trans
      (by norm_num))
  have sub := gross_subadd s c p norm
  have hb : BddBelow (Set.range fun n : ℕ => gross s c p n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (add_nonneg (nonnegative_defect s c p n) (by positivity)) (by positivity)
  have corr : Tendsto (fun n : ℕ => (2*allowance K)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((Information.ordinary_rate p).sub (sub.tendsto_lim hb)).add corr
  rw [add_zero] at h
  refine ⟨_,h.congr fun n => ?_⟩
  unfold gross defect
  ring

theorem eventual_spread (norm : Layout.normalized s c)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {N m : ℕ} {S : Finset ℕ} (a : Layout N n m S),
      n ≤ N → conditioned s c p N - (∑ j, conditioned s c p (a.len j)) ≤ ε*N := by
  obtain ⟨h,lim⟩ := exists_limit s c p norm
  have lo := lim.eventually_const_lt (sub_lt_self h (half_pos pos))
  have hi := lim.eventually_lt_const (lt_add_of_pos_right h (half_pos pos))
  obtain ⟨n₀,ok⟩ := eventually_atTop.1 ((lo.and hi).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop n₀] with n hn N m S a hN
  have small (j : Fin m) : (h-ε/2)*a.len j ≤ conditioned s c p (a.len j) := by
    obtain ⟨⟨lower,_⟩,large⟩ := ok _ (hn.trans (a.short j))
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr large)).mp lower).le
  have bill := Finset.sum_le_sum (s := Finset.univ) fun j _ => small j
  rw [←Finset.mul_sum,←Nat.cast_sum,a.total] at bill
  obtain ⟨⟨_,upper⟩,large⟩ := ok _ (hn.trans hN)
  have total := (div_lt_iff₀ (Nat.cast_pos.mpr large)).mp upper
  linarith only [total,bill]

end CutOverlaps.Dictionary.Natural
