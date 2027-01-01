import Heights.Laws

/-! # Diffuse address laws and compatible images -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Addresses

open RowWalk Address
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable [MeasurableSpace I] [MeasurableSingletonClass I]
    {B : S → Measure (ℕ → I)} {n : ℕ}

abbrev Law (P : Chain S I) (H M : S → ℝ) (D L : ℝ)
    (B : S → Measure (ℕ → I)) :=
  Family P H M D L (fun _ ↦ Address.prepend) univ B

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] in
lemma prepend_cont [TopologicalSpace I] (i : I) : Continuous (Address.prepend i) := by
  apply continuous_pi
  rintro (_|n)
  · exact continuous_const
  · exact continuous_apply n

theorem addresses [Nonempty I] (w : Walk P H M D J) (L : ℝ) :
    ∃ B, Law P H M D L B := by
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  letI : MetricSpace (ℕ → I) := TopologicalSpace.metrizableSpaceMetric _
  exact construct w (A := fun _ ↦ Address.prepend) (fun _ ↦ prepend_cont)
    isCompact_univ univ_nonempty (fun _ _ _ _ ↦ mem_univ _) L

def box (v : Word I n) := Escape.initial n ⁻¹' {v}

omit [Fintype I] in
lemma box_meas (v : Word I n) : MeasurableSet (box v) :=
  Escape.initial_meas n (measurableSet_singleton _)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] in
lemma box_cons (i j : I) (v : Word I n) :
    Address.prepend i ⁻¹' box (n := n+1) (Fin.cons j v) = if i = j then box v else ∅ := by
  have he (ω : ℕ → I) :
      Escape.initial (n+1) (Address.prepend i ω) = Fin.cons i (Escape.initial n ω) := by
    funext k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp [Escape.initial,Address.prepend]
    · simp [Escape.initial,Address.prepend]
  ext ω
  change Escape.initial _ (Address.prepend i ω) = _ ↔ _
  rw [he]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    constructor
    · intro hh
      change Escape.initial n ω = v
      funext a
      simpa only [Fin.cons_succ] using congrFun hh a.succ
    · intro hh
      change Escape.initial n ω = v at hh
      rw [hh]
  rw [if_neg h]
  exact iff_of_false (fun hn ↦ h (by simpa using congrFun hn 0)) (notMem_empty _)

omit [MeasurableSingletonClass I] in
lemma start (R : Law P H M D L B) (s : S) (v : Word I 0) :
    (B s).real (box v) = V P H M D L s := by
  rw [show box v = univ from eq_univ_of_forall (fun ω ↦
    show Escape.initial 0 ω = v from Subsingleton.elim _ _)]
  exact R.mass s

lemma enter (R : Law P H M D L B) (hs : 0 < lift H L s)
    (i : I) (v : Word I n) :
    (B s).real (box (n := n+1) (Fin.cons i v)) =
      P.p s i * (B (P.move s i)).real (box v) := by
  rw [R.push s hs _ (box_meas _),Finset.sum_eq_single i]
  · rw [box_cons,if_pos rfl]
  · intro j _ hj
    simp only [box_cons,if_neg hj,measureReal_empty,mul_zero]
  · simp

end Addresses

section Reading

open RowWalk Address
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable [MeasurableSpace I] [MeasurableSingletonClass I]
    {B : S → Measure (ℕ → I)} {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {Y : S → (ℕ → I) → X}
    {K : Set X} {A : S → I → X → X}

omit [MeasurableSingletonClass I] in
theorem image (R : Law P H M D L B)
    (hm : ∀ s, Measurable (Y s)) (ha : ∀ s i, Measurable (A s i))
    (hk : MeasurableSet K) (ht : ∀ s ω, Y s ω ∈ K)
    (he : ∀ s i ω, Y s (Address.prepend i ω) = A s i (Y (P.move s i) ω)) :
    Family P H M D L A K (fun s ↦ (B s).map (Y s)) := by
  haveI := R.finite
  refine ⟨fun _ ↦ inferInstance,fun s ↦ ?_,fun s ↦ ?_,?_⟩
  · rw [Measure.real,Measure.map_apply (hm s) MeasurableSet.univ,preimage_univ]
    exact R.mass s
  · exact (ae_map_iff (hm s).aemeasurable hk).mpr (ae_of_all _ (ht _))
  · intro s hs F hf
    have hh : ((B s).map (Y s)).real F = (B s).real (Y s ⁻¹' F) := by
      rw [Measure.real,Measure.map_apply (hm s) hf]
      rfl
    rw [hh,R.push s hs _ (hm s hf)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hu : Address.prepend i ⁻¹' (Y s ⁻¹' F) =
        Y (P.move s i) ⁻¹' (A s i ⁻¹' F) := by
      ext ω
      simp only [mem_preimage,he]
    rw [hu,Measure.real,Measure.real,Measure.map_apply (hm _) (ha s i hf)]

omit [MeasurableSingletonClass I] in
lemma measure_total (R : Law P H M D L B) (s : S) : B s univ =
    ENNReal.ofReal (V P H M D L s) := by
  haveI := R.finite
  rw [← R.mass s,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Reading

section Diffuse

open RowWalk Address
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable [MeasurableSpace I] [MeasurableSingletonClass I]
    {B : S → Measure (ℕ → I)} {n : ℕ}
variable (w : Walk P H M D J) (R : Law P H M D L B) {b : ℕ} {v : ℝ}
variable {q : ℝ}

include w R

lemma prefix_cap (hq : 0 ≤ q) (hp : ∀ s i, P.p s i ≤ q)
    (s : S) (z : Word I n) : (B s).real (box z) ≤
      q^n * (V P H M D L s + n*(2*(D+J))) := by
  induction n generalizing s with
  | zero => simp only [start R,pow_zero,Nat.cast_zero,zero_mul,add_zero,one_mul,le_rfl]
  | succ n ih =>
    by_cases hs : 0 < lift H L s
    · let t : Word I n := fun k ↦ z k.succ
      have hh : z = Fin.cons (z 0) t := by
        funext k
        refine Fin.cases ?_ (fun a ↦ ?_) k <;> simp [t]
      have ht := ih (P.move s (z 0)) t
      rw [hh,enter R hs,pow_succ',mul_assoc]
      apply mul_le_mul (hp s (z 0)) _ measureReal_nonneg hq
      refine ht.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq n))
      rw [Nat.cast_succ]
      linarith only [(abs_le.mp (increment w hs (z 0))).2]
    have hu : (B s).real (box z) = 0 := by
      rw [null R w (le_of_not_gt hs)]
      simp [Measure.real]
    rw [hu]
    exact mul_nonneg (pow_nonneg hq _) (add_nonneg (positive w L s)
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg w.D0 w.J0))))

theorem diffuse (hq : 0 ≤ q) (hu : q < 1) (hp : ∀ s i, P.p s i ≤ q)
    (s : S) : NoAtoms (B s) := by
  haveI := R.finite s
  constructor
  intro ω
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).mul_const (V P H M D L s)
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hu).mul_const (2*(D+J))
  have ht := h₁.add h₂
  rw [zero_mul,zero_mul,add_zero] at ht
  refine ge_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
  have hh : {ω} ⊆ box (Escape.initial k ω) := singleton_subset_iff.mpr rfl
  exact ((measureReal_mono hh).trans (prefix_cap w R hq hp s _)).trans_eq (by ring)

end Diffuse

end Heights
end
