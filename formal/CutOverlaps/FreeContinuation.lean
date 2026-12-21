import CutOverlaps.ReadPrefix

/-! Condition after H and leave the test event arbitrary on the
post-H coordinates. The first independent cut gives the exact
word mass, with no comparison of densities. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid Avoid

variable {A : Type*} [MeasurableSpace A] [Nonempty A] {m : ℕ}

def insertWord (H : Word A m) (x : Path A) := splice m (extend H,x)

theorem measurable_insert (H : Word A m) : Measurable (insertWord H) :=
  (measurable_splice _).comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace A] in
theorem insert_later (H : Word A m) (E : Set (Path A)) :
    later m (insertWord H ⁻¹' E) := by
  intro x y eq
  have same : insertWord H x = insertWord H y := by
    funext i
    by_cases h : i < m
    · simp only [insertWord,splice,h,if_true]
    simp only [insertWord,splice,h,if_false,eq i (not_lt.mp h)]
  simp only [mem_preimage,same]

omit [MeasurableSpace A] in
theorem insert_equiv (H : Word A m) {E : Set (Path A)} (h : later 0 E)
    (x : Path A) (hx : x ∈ wordEvent H) :
    x ∈ E ↔ insertWord H x ∈ E := by
  refine h _ _ (fun i hi => ?_)
  by_cases early : i < (m:ℤ)
  · have same : block 0 m x = block 0 m (extend H) := by rw [read_extend]; exact hx
    have value := congrFun same ⟨i.toNat,by omega⟩
    simp only [block,Nat.cast_zero,zero_add,Int.toNat_of_nonneg (show 0 ≤ i by omega)] at value
    simp only [insertWord,splice,early,if_true,value]
  simp only [insertWord,splice,early,if_false]

variable [MeasurableSingletonClass A] {R E : Set (Path A)} {c : ℕ → ℤ} {k : ℕ}

theorem freeze_H (p : Process A) (cuts : FirstCut c m (k+1))
    (tail : later m R) (mR : MeasurableSet R) (H : Word A m)
    (h : later 0 E) (mE : MeasurableSet E) :
    (ProbabilityTheory.cond (p.reference c (k+1)) R).real (E ∩ wordEvent H) =
      wordProb p H * (ProbabilityTheory.cond (p.reference c (k+1)) R).real (insertWord H ⁻¹' E) := by
  let S := R ∩ (insertWord H ⁻¹' E)
  have tailS : later m S :=
    fun x y eq => and_congr (tail x y eq) (insert_later H E x y eq)
  have mS : MeasurableSet S := mR.inter (measurable_insert H mE)
  have eq : R ∩ (E ∩ wordEvent H) = S ∩ (block 0 m ⁻¹' {H}) := by
    ext x
    change (x ∈ R ∧ x ∈ E ∧ x ∈ wordEvent H) ↔
      (x ∈ R ∧ insertWord H x ∈ E) ∧ x ∈ wordEvent H
    rw [and_assoc]
    exact and_congr_right fun _ => and_congr_left fun hx => insert_equiv H h x hx
  rw [conditional_real _ mR,conditional_real _ mR,eq,measureReal_def,
    free_prefix p (measurableSet_singleton H) k cuts mS tailS,ENNReal.toReal_mul,
    mul_comm,mul_div_assoc]
  rfl

end CutOverlaps.Angles
