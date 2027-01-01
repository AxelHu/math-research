import Escape.PathLaw

/-! # Direct monotone construction of the killed potential -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Iterates

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}

def lift (H : S → ℝ) (L : ℝ) (s : S) := H s + L

/-- Start from a convex lower bound for the corrected stopped value.
We require the walk to be centred, with bounded correction and jumps. -/
def iterate (P : Chain S I) (H M : S → ℝ) (D L : ℝ) : ℕ → S → ℝ
  | 0, s => max 0 (M s + L - D)
  | n+1, s => if 0 < lift H L s then
      P.step (iterate P H M D L n) s else 0

lemma nonnegative (P : Chain S I) (H M : S → ℝ) (D L : ℝ) (n : ℕ) (s : S) :
    0 ≤ iterate P H M D L n s := by
  induction n generalizing s with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [iterate]
    split
    · exact (P.step_const 0 s).symm.le.trans (P.step_mono fun _ ↦ ih _)
    · exact le_rfl

lemma lifts (P : Chain S I) (H M : S → ℝ) (D : ℝ) (h : L ≤ U) (n : ℕ) (s : S) :
    iterate P H M D L n s ≤ iterate P H M D U n s := by
  induction n generalizing s with
  | zero => exact max_le_max le_rfl (by linarith)
  | succ n ih =>
    by_cases hl : 0 < lift H L s
    · have hu : 0 < lift H U s := hl.trans_le (add_le_add_right h _)
      rw [iterate,iterate,if_pos hl,if_pos hu]
      exact P.step_mono fun _ ↦ ih _
    · rw [iterate,if_neg hl]
      exact nonnegative _ _ _ _ _ _ _

variable (w : Walk P H M D J)
include w

lemma inactive (hh : lift H L s ≤ 0) (n : ℕ) :
    iterate P H M D L n s = 0 := by
  cases n with
  | zero =>
    apply max_eq_left
    unfold lift at hh
    linarith only [hh,(abs_le.mp (w.correct s)).2]
  | succ n => rw [iterate,if_neg hh.not_gt]

lemma translated (a : ℝ) (s : S) : P.step (fun t ↦ M t + a) s = M s + a := by
  rw [P.step_add M (fun _ ↦ a),w.centred,P.step_const]

lemma increasing (L : ℝ) (s : S) : Monotone fun n ↦ iterate P H M D L n s := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    by_cases hl : 0 < lift H L s
    · refine max_le (nonnegative _ _ _ _ _ _ _) ?_
      simp only [iterate,if_pos hl]
      rw [add_sub_assoc,← translated w (L-D) s]
      apply P.step_mono
      intro i
      change M (P.move s i) + (L-D) ≤ max 0 (M (P.move s i) + L - D)
      rw [add_sub_assoc]
      exact le_max_right _ _
    · rw [inactive w (le_of_not_gt hl),inactive w (le_of_not_gt hl)]
  | succ n ih =>
    simp only [iterate]
    split
    · exact P.step_mono fun _ ↦ ih _
    · exact le_rfl

end Iterates

section Harmonic

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}

def V (P : Chain S I) (H M : S → ℝ) (D L : ℝ) (s : S) :=
  ⨆ n : ℕ, iterate P H M D L n s

variable (w : Walk P H M D J)
include w

lemma next_lower (hs : 0 < lift H L s) (i : I) :
    0 ≤ M (P.move s i) + (L+D+J) := by
  unfold lift at hs
  linarith only [hs,(abs_le.mp (w.correct s)).1,(abs_le.mp (w.jump s i)).1]

lemma upper (n : ℕ) (hs : 0 < lift H L s) :
    iterate P H M D L n s ≤ M s + (L+D+J) := by
  induction n generalizing s with
  | zero =>
    unfold lift at hs
    exact max_le (by linarith only [hs,(abs_le.mp (w.correct s)).1,w.J0])
      (by linarith only [w.D0,w.J0])
  | succ n ih =>
    rw [iterate,if_pos hs,← translated w (L+D+J)]
    apply P.step_mono
    intro i
    by_cases h : 0 < lift H L (P.move s i)
    · exact ih h
    rw [inactive w (le_of_not_gt h)]
    exact next_lower w hs i

lemma bounded (L : ℝ) (s : S) :
    BddAbove (Set.range fun n ↦ iterate P H M D L n s) := by
  by_cases h : 0 < lift H L s
  · exact ⟨_,forall_mem_range.mpr (fun n ↦ upper w n h)⟩
  exact ⟨0,forall_mem_range.mpr fun n ↦ (inactive w (le_of_not_gt h) n).le⟩

lemma limit (L : ℝ) (s : S) :
    Tendsto (fun n ↦ iterate P H M D L n s) atTop (𝓝 (V P H M D L s)) :=
  tendsto_atTop_ciSup (increasing w L s) (bounded w L s)

lemma lower (L : ℝ) (s : S) :
    max 0 (M s + L - D) ≤ V P H M D L s := le_ciSup (bounded w L s) 0

lemma positive (L : ℝ) (s : S) : 0 ≤ V P H M D L s :=
  (le_max_left _ _).trans (lower w L s)

lemma control (hs : 0 < lift H L s) : V P H M D L s ≤ M s + (L+D+J) :=
  ciSup_le (fun n ↦ upper w n hs)

lemma dead (hs : lift H L s ≤ 0) : V P H M D L s = 0 :=
  le_antisymm (ciSup_le fun n ↦ (inactive w hs n).le) (positive w L s)

theorem monotone_mass (s : S) : Monotone (fun L ↦ V P H M D L s) :=
  fun L U h ↦ le_of_tendsto_of_tendsto (limit w L s) (limit w U s)
    (Eventually.of_forall fun n ↦ lifts _ _ _ _ h n s)

theorem harmonic (hs : 0 < lift H L s) :
    V P H M D L s = P.step (V P H M D L) s := by
  apply tendsto_nhds_unique ((limit w L s).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_def,iterate,if_pos hs,Chain.step]
  exact tendsto_finset_sum _ fun i _ ↦ (limit w L _).const_mul _

end Harmonic

section Corrections

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable (w : Walk P H M D J)
include w

lemma near (hs : 0 < lift H L s) :
    |V P H M D L s - lift H L s| ≤ 2*D+J := by
  have hu := control w hs
  have hl := (le_max_right _ _).trans (lower w L s)
  unfold lift
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (w.correct s)).1,w.J0],
    by linarith [(abs_le.mp (w.correct s)).2]⟩

lemma increment (hs : 0 < lift H L s) (i : I) :
    |V P H M D L (P.move s i) - V P H M D L s| ≤ 2*(D+J) := by
  have lo (t) := (le_max_right _ _).trans (lower w L t)
  have hh : V P H M D L (P.move s i) ≤ M (P.move s i) + (L+D+J) := by
    rcases lt_or_ge 0 (lift H L (P.move s i)) with h|h
    · exact control w h
    rw [dead w h]
    exact next_lower w hs i
  have hj := abs_le.mp (w.jump s i)
  exact abs_le.mpr ⟨by linarith only [lo (P.move s i),hj.1,control w hs],
    by linarith only [lo s,hj.2,hh]⟩

lemma between (hs : 0 < lift H L s) (h : L ≤ U) :
    V P H M D U s - V P H M D L s ≤ U-L+2*D+J := by
  have hu : 0 < lift H U s := hs.trans_le (add_le_add_right h _)
  linarith only [control w hu,(le_max_right _ _).trans (lower w L s)]

lemma lifted (L : ℝ) : Walk P (lift H L) (lift M L) D J := by
  refine ⟨w.D0,w.J0,?_,translated w L,?_⟩
  · simpa only [lift,add_sub_add_right_eq_sub] using w.correct
  · simpa only [lift,add_sub_add_right_eq_sub] using w.jump

omit w in
lemma block_lift (L : ℝ) (P : Chain S I) (M : S → ℝ) (b : ℕ) (s : S) :
    P.atTime (fun t ↦ (lift M L t - lift M L s)^2) b s =
      P.atTime (fun t ↦ (M t - M s)^2) b s := by
  simp only [lift,add_sub_add_right_eq_sub]

end Corrections

section Bias

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}

def rates (P : Chain S I) (H M : S → ℝ) (D L : ℝ) (s : S) (i : I) :=
  if 0 < V P H M D L s then
    P.p s i * V P H M D L (P.move s i) / V P H M D L s
  else P.p s i

variable (w : Walk P H M D J)
include w

lemma rates_nn (L : ℝ) (s : S) (i : I) : 0 ≤ rates P H M D L s i := by
  unfold rates
  split
  · exact div_nonneg (mul_nonneg (P.nonneg _ _) (positive w _ _)) (positive w _ _)
  · exact P.nonneg _ _

lemma rates_total (L : ℝ) (s : S) : ∑ i, rates P H M D L s i = 1 := by
  by_cases hv : 0 < V P H M D L s
  · have h : 0 < lift H L s :=
      lt_of_not_ge fun h ↦ hv.ne' (dead w h)
    simp only [rates,if_pos hv,← Finset.sum_div]
    change P.step (V P H M D L) s / V P H M D L s = 1
    rw [← harmonic w h,div_self hv.ne']
  simpa only [rates,if_neg hv] using P.total s

lemma pay (hs : 0 < lift H L s) (i : I) :
    V P H M D L s * rates P H M D L s i = P.p s i * V P H M D L (P.move s i) := by
  by_cases hv : 0 < V P H M D L s
  · rw [rates,if_pos hv,mul_div_cancel₀ _ hv.ne']
  have hn := le_antisymm (le_of_not_gt hv) (positive w L s)
  rw [hn,zero_mul]
  refine le_antisymm (mul_nonneg (P.nonneg _ _) (positive w _ _)) ?_
  calc
    _ ≤ P.step (V P H M D L) s :=
      Finset.single_le_sum (f := fun j ↦ P.p s j * V P H M D L (P.move s j))
        (fun j _ ↦ mul_nonneg (P.nonneg _ _) (positive w _ _)) (Finset.mem_univ i)
    _ = _ := (harmonic w hs).symm.trans hn

def change (w : Walk P H M D J) (L : ℝ) : Chain S I :=
  ⟨P.move,rates P H M D L,rates_nn w L,rates_total w L⟩

end Bias

end Heights
end
