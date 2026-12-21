import CutOverlaps.PastRestriction

/-! A test may depend on the direction selected after seeing
the past and a bounded label. The change of law is used once,
on the single event obtained by disjoint selection. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past
open Cells Finset
variable {A K : Type*} [MeasurableSpace A] [Fintype K]
    (p : Process A) (C : Cells (Path A)) (L : Path A → K → Fin 7)

theorem splice_bound {E : Set (Path A)} (m : MeasurableSet E) {b : ℝ}
    (bound : ∀ x, p.law.real {y | splice 0 (x,y) ∈ E} ≤ b) :
    (joint p.law 0).real E ≤ b := by
  let F := splice 0 ⁻¹' E
  have mf : MeasurableSet F := m.preimage (measurable_splice _)
  have eq : (joint p.law 0).real E = (p.law.prod p.law).real F := by
    rw [measureReal_def,joint,Measure.map_apply (measurable_splice _) m]
    rfl
  let f := F.indicator (1:Path A × Path A → ℝ)
  have it : Integrable f (p.law.prod p.law) := (integrable_const _).indicator mf
  rw [eq,←integral_indicator_one mf]
  change (∫ z, f z ∂p.law.prod p.law) ≤ _
  rw [integral_prod f it]
  refine (integral_mono it.integral_prod_left (integrable_const _)
    (show _ ≤ (fun _ => b) from ?_)).trans_eq ?_
  · intro x
    let S := Prod.mk x ⁻¹' F
    have ms : MeasurableSet S := mf.preimage measurable_prodMk_left
    change (∫ y, S.indicator (1:Path A → ℝ) y ∂p.law) ≤ _
    rw [integral_indicator_one ms]
    exact bound x
  rw [integral_const,probReal_univ,one_smul]

theorem splice_choose {S E : ℕ → Set (Path A)}
    (known : ∀ i, MeasurableSet[complete L] (S i))
    (dis : Pairwise (Disjoint on S)) {b : ℝ} (pos : 0 < b)
    (bound : ∀ i x, p.law.real {y | splice 0 (x,y) ∈ E i} ≤ b)
    (J : Finset ℕ) (x : Path A) :
    p.law.real {y | splice 0 (x,y) ∈ ⋃ i ∈ J, S i ∩ E i} ≤
      Fintype.card (K → Fin 7) * b := by
  let R := ⋃ i ∈ J, S i ∩ E i
  let V (u : K → Fin 7) := {y | splice 0 (x,y) ∈ R ∧ L (splice 0 (x,y)) = u}
  have cost (u) : p.law.real (V u) ≤ b := by
    rcases (V u).eq_empty_or_nonempty with z|live
    · rw [z,measureReal_empty]
      exact pos.le
    obtain ⟨z,hz,hL⟩ := live
    obtain ⟨i,_,hi,_⟩ := Set.mem_iUnion₂.mp hz
    refine (measureReal_mono ?_).trans (bound i x)
    rintro y ⟨hy,hyL⟩
    obtain ⟨j,_,hj,he⟩ := Set.mem_iUnion₂.mp hy
    have k := (equal_past L (known j) x y z (hyL.trans hL.symm)).mp hj
    have eq : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (dis ne) hi k
    exact eq.symm ▸ he
  have incl : {y | splice 0 (x,y) ∈ R} ⊆ ⋃ u ∈ univ, V u :=
    fun y hy => Set.mem_iUnion₂.mpr ⟨_,mem_univ _,hy,rfl⟩
  refine (measureReal_mono incl (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun u _ => cost u).trans_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]

end CutOverlaps.Dictionary.Past
