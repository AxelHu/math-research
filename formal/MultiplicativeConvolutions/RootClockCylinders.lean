import MultiplicativeConvolutions.ClockWordCylinder
import MultiplicativeConvolutions.CodedCylinderDiameters

/-! Cells at the successive root times of the actual original clocks
are real product prefix cylinders. They refine at *every* increasing
real time, and their images shrink uniformly on heterogeneous arms. -/
noncomputable section
namespace MultiplicativeConvolutions.RootClockCylinders
open Set Filter MeasureTheory
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RenewalCutSemigroup
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ClockActualWordCut
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.CompactSubsystemCoding
open scoped Classical
variable {I : Type*} {m : I→ℕ}
  (s : ∀ i,Fin (m i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)

instance letterListSpace (n : ℕ) : MeasurableSpace (List (Fin n)) := ⊤
instance letterListSingleton (n : ℕ) : MeasurableSingletonClass (List (Fin n)) := ⟨fun _=>trivial⟩

abbrev Key (m : I→ℕ) := ∀ i,List (Fin (m i))
def rootCut (t : ℝ) (x : Path m) (i : I) := firstCut (clockDuration (s i)) ha (hA i) (x i) t
def key (t : ℝ) (x : Path m) : Key m := fun i=>prefixList (x i) (rootCut s ha hA t x i)

theorem measurable_key (t : ℝ) : Measurable (key s ha hA t) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_of_measurable_index (measurable_selected_cut (clockDuration (s i)) ha (hA i) (measurable_pi_apply i) measurable_const)
      (fun n (x : Path m)=>prefixList (x i) n)
  intro n
  exact (measurable_of_countable (List.ofFn : (Fin n→Fin (m i))→List (Fin (m i)))).comp
    (measurable_pi_lambda _ fun j=>(measurable_pi_apply j.val).comp (measurable_pi_apply i))

theorem key_eq_iff (t : ℝ) (x y : Path m) : key s ha hA t x=key s ha hA t y ↔
    ∀ i j,j<rootCut s ha hA t x i→x i j=y i j := by
  constructor
  · intro h i j hj
    have H := congrFun h i
    change prefixList (x i) _=prefixList (y i) _ at H
    have hn := congrArg List.length H
    simp only [length_prefixList] at hn
    rw [←hn] at H
    exact congrFun (List.ofFn_injective H) ⟨j,hj⟩
  · intro h
    funext i
    have hh := firstCut_prefix_invariant (clockDuration (s i)) ha (hA i) t (h i)
    change prefixList (x i) _=prefixList (y i) (firstCut (clockDuration (s i)) ha (hA i) (y i) t)
    rw [hh]
    exact congrArg List.ofFn (funext fun j=>h i j j.isLt)

theorem nested_key {t T : ℝ} (ht : t≤T) {x y : Path m} (h : key s ha hA T x=key s ha hA T y) :
    key s ha hA t x=key s ha hA t y := by
  apply (key_eq_iff s ha hA t x y).2
  intro i j hj
  exact (key_eq_iff s ha hA T x y).1 h i j (hj.trans_le (cut_mono _ ha (hA i) (x i) ht))

variable [Fintype I] {E : I→Set ℝ}
theorem shrink_at_integer_times (C : ∀ i,CodingData (E i) (m i)) {W : ℝ} (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,∀ x y : Path m,key s ha hA n x=key s ha hA n y→
      dist (fun i=>(C i).code (x i)) (fun i=>(C i).code (y i))<ε := by
  choose N hN using fun i=>common_prefix_depth (C i) hε
  let L := Finset.univ.sup N
  obtain ⟨n,hn⟩ := exists_nat_gt ((L:ℝ)*W)
  filter_upwards [eventually_ge_atTop n] with k hk
  intro x y hxy
  apply (dist_pi_lt_iff hε).mpr
  intro i
  let j := rootCut s ha hA k x i
  have hu : (k:ℝ)≤(j:ℝ)*W := (firstCut_reaches (clockDuration (s i)) ha (hA i) (x i) (k:ℝ)).trans
    (by simpa [elapsed] using elapsed_upper_extra (clockDuration (s i)) (hW i) (x i) 0 j)
  have hL : L≤j := by
    by_contra! h
    have := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h : (j:ℝ)<L) hW₀
    linarith only [hu,this,hn,(Nat.cast_le.mpr hk : (n:ℝ)≤k)]
  exact hN i j ((Finset.le_sup (f:=N) (Finset.mem_univ i)).trans hL) (x i) (y i) ((key_eq_iff s ha hA k x y).1 hxy i)
end MultiplicativeConvolutions.RootClockCylinders
