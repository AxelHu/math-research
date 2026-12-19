import MultiplicativeConvolutions.DependentShiftedCuts
import Mathlib.Probability.Martingale.Basic

/-! The original information revealed up to a clock stop is the
finite sigma-algebra of its actual stopped key. These sigma-algebras
are nested under increasing deterministic clock depths. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalStoppedKeyFiltration

open Set Filter MeasureTheory
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentShiftedCuts
open scoped Classical

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
  (s : ∀ i,Fin (n i)→ℝ) {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (c : State I)

def cap (t : ℝ) (i : I) : ℕ := ⌈(t-(c i).1)/δ⌉₊

omit [Fintype I] [∀ i,NeZero (n i)] in
include hδ in
theorem cap_bound (t : ℝ) (i : I) : t-(c i).1≤((cap (δ:=δ) c t i : ℕ):ℝ)*δ :=
  (div_le_iff₀ hδ).mp (Nat.le_ceil _)

abbrev keys (t : ℝ) := Joint n (cap (δ:=δ) c t)

theorem exists_key (t : ℝ) (x : Path n) :
    ∃ w∈shiftedGoodKeys s hδ hD t c (cap (δ:=δ) c t),x∈stopCell w := by
  have h : x∈⋃ w∈shiftedGoodKeys s hδ hD t c (cap (δ:=δ) c t),stopCell w := by
    rw [(shifted_cut_partition s hδ hD t c _ (cap_bound hδ c t)).1]
    exact mem_univ _
  simpa only [mem_iUnion,exists_prop] using h

def key (t : ℝ) (x : Path n) : keys (δ:=δ) (n:=n) c t := (exists_key s hδ hD c t x).choose

theorem key_spec (t : ℝ) (x : Path n) :
    key s hδ hD c t x∈shiftedGoodKeys s hδ hD t c (cap (δ:=δ) c t) ∧
      x∈stopCell (key s hδ hD c t x) := (exists_key s hδ hD c t x).choose_spec

theorem key_eq_of_mem (t : ℝ) {x : Path n} {w : keys (δ:=δ) (n:=n) c t}
    (hw : w∈shiftedGoodKeys s hδ hD t c (cap (δ:=δ) c t)) (hx : x∈stopCell w) :
    key s hδ hD c t x=w := by
  by_contra hh
  have hDis := (shifted_cut_partition s hδ hD t c _ (cap_bound hδ c t)).2
    (key_spec s hδ hD c t x).1 hw hh
  exact Set.disjoint_left.mp hDis (key_spec s hδ hD c t x).2 hx

theorem key_measurable (t : ℝ) :
    @Measurable (Path n) (keys (δ:=δ) (n:=n) c t) inferInstance ⊤ (key s hδ hD c t) := by
  letI : MeasurableSpace (keys (δ:=δ) (n:=n) c t) := ⊤
  apply measurable_to_countable'
  intro w
  by_cases hw : w∈shiftedGoodKeys s hδ hD t c (cap (δ:=δ) c t)
  · have h : key s hδ hD c t ⁻¹' {w}=stopCell w := by
      ext x
      change key s hδ hD c t x=w ↔ _
      exact ⟨fun e=>e ▸ (key_spec s hδ hD c t x).2,
        fun hx=>key_eq_of_mem s hδ hD c t hw hx⟩
    rw [h]
    exact measurable_stopCell w
  · have h : key s hδ hD c t ⁻¹' {w}=∅ := by
      ext x
      change key s hδ hD c t x=w ↔ False
      exact ⟨fun e=>hw (e ▸ (key_spec s hδ hD c t x).1),False.elim⟩
    rw [h]
    exact MeasurableSet.empty

abbrev stopSigma (t : ℝ) : MeasurableSpace (Path n) :=
  MeasurableSpace.comap (key s hδ hD c t) ⊤

omit [Fintype I] [∀ i,NeZero (n i)] in
theorem stateCut_time_mono (x : Path n) {t u : ℝ} (htu : t≤u) (i : I) :
    stateCut s hδ hD t c x i≤stateCut s hδ hD u c x i := by
  apply Nat.find_min' (exists_cut (clockDuration (s i)) hδ (hD i) (x i) (t-(c i).1))
  exact (sub_le_sub_right htu _).trans
    (firstCut_reaches (clockDuration (s i)) hδ (hD i) (x i) (u-(c i).1))

theorem earlier_key_eq_extend_later (x : Path n) {t u : ℝ} (htu : t≤u) :
    key s hδ hD c t x=key s hδ hD c t (fun i=>extend (key s hδ hD c u x i)) := by
  let w := key s hδ hD c t x
  let z := key s hδ hD c u x
  have hw := key_spec s hδ hD c t x
  have hz := key_spec s hδ hD c u x
  have hKey (q : ℝ) (i : I) : stateCut s hδ hD q c x i=(key s hδ hD c q x i).1.val :=
    cell_cut_eq (clockDuration (s i)) hδ (hD i) ((Finset.mem_filter.mp
      (key_spec s hδ hD c q x).1).2 i) ((key_spec s hδ hD c q x).2 i (mem_univ i))
  symm
  apply key_eq_of_mem s hδ hD c t hw.1
  intro i _
  apply (mem_cell_iff (w i).2 (extend (z i))).mpr
  intro j
  have hlo : (w i).1.val≤(z i).1.val := by
    unfold w z
    rw [←hKey,←hKey]
    exact stateCut_time_mono s hδ hD c x htu i
  rw [StoppedCylinders.extend,dif_pos (j.isLt.trans_le hlo)]
  calc
    _ = x i j.val := ((mem_cell_iff (z i).2 (x i)).mp (hz.2 i (mem_univ i)) _).symm
    _ = _ := (mem_cell_iff (w i).2 (x i)).mp (hw.2 i (mem_univ i)) j

theorem stopSigma_mono : Monotone (stopSigma s hδ hD c) := by
  intro t u htu
  let f (w : keys (δ:=δ) (n:=n) c u) := key s hδ hD c t (fun i=>extend (w i))
  have hEq : key s hδ hD c t=f ∘ key s hδ hD c u :=
    funext fun x=>earlier_key_eq_extend_later s hδ hD c x htu
  have hf : @Measurable _ _ ⊤ ⊤ f := fun _ _=>trivial
  unfold stopSigma
  rw [hEq]
  exact (hf.comp (Measurable.of_comap_le le_rfl)).comap_le

def stoppedFiltration (T : ℕ→ℝ) (hT : Monotone T) : Filtration ℕ (inferInstance : MeasurableSpace (Path n)) where
  seq := fun j=>stopSigma s hδ hD c (T j)
  mono' := (stopSigma_mono s hδ hD c).comp hT
  le' j := (key_measurable s hδ hD c (T j)).comap_le

end MultiplicativeConvolutions.OriginalStoppedKeyFiltration
