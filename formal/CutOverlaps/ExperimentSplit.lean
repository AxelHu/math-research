import CutOverlaps.Experiment

/-! The comparison experiment has two genuine cuts. The past is
independent of the whole nonnegative path, and the word is
independent of the tail starting immediately after that word. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid

variable {A : Type*} [MeasurableSpace A] {p : Process A}
    {b : ℕ} {V U : Set (Path A)} {σ : Measure (Future A)} [IsProbabilityMeasure σ]

def later (b : ℕ) (V : Set (Path A)) :=
  ∀ x y : Path A, (∀ i, (b:ℤ) ≤ i → x i = y i) → (x ∈ V ↔ y ∈ V)

def earlier (U : Set (Path A)) :=
  ∀ x y : Path A, (∀ i, i < 0 → x i = y i) → (x ∈ U ↔ y ∈ U)

omit [MeasurableSpace A] in
theorem later.zero (h : later b V) : later 0 V :=
  fun x y e => h x y (fun i hi => e i (by omega))

omit [MeasurableSpace A] in
theorem later.in_right (h : later b V) :
    splice (A := A) 0 ⁻¹' V = univ ×ˢ V := by
  ext ⟨x,y⟩
  change splice 0 (x,y) ∈ V ↔ x ∈ univ ∧ y ∈ V
  simp only [mem_univ,true_and]
  apply h.zero
  intro i hi
  simp only [Nat.cast_zero] at hi
  simp only [splice,not_lt.mpr hi,if_false]

omit [MeasurableSpace A] in
theorem earlier.in_left (h : earlier U) :
    splice (A := A) 0 ⁻¹' U = U ×ˢ univ := by
  ext ⟨x,y⟩
  change splice 0 (x,y) ∈ U ↔ x ∈ U ∧ y ∈ univ
  simp only [mem_univ,and_true]
  apply h
  intro i hi
  simp only [splice,hi,if_true]

theorem later.mass {n : ℕ} (h : later n V) (mV : MeasurableSet V) :
    experiment p b σ V = right p b σ V := by
  rw [experiment,Measure.map_apply (measurable_splice _) mV,h.in_right,
    Measure.prod_prod,measure_univ,one_mul]

theorem independent_past (hU : earlier U) (hV : later 0 V)
    (mU : MeasurableSet U) (mV : MeasurableSet V) :
    experiment p b σ (V ∩ U) = experiment p b σ V * experiment p b σ U := by
  have eq : splice (A := A) 0 ⁻¹' (V ∩ U) = U ×ˢ V := by
    rw [preimage_inter,hV.in_right,hU.in_left]
    ext x
    simp [and_comm]
  rw [experiment,Measure.map_apply (measurable_splice _) (mV.inter mU),eq,
    Measure.map_apply (measurable_splice _) mV,hV.in_right,
    Measure.map_apply (measurable_splice _) mU,hU.in_left,
    Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,
    mul_one,one_mul,mul_comm]

omit [MeasurableSpace A] in
theorem word_later (w : Word A b) : later 0 (wordEvent w) := by
  intro x y h
  have e : block 0 b x = block 0 b y := by
    funext i
    apply h
    omega
  change block 0 b x = w ↔ block 0 b y = w
  rw [e]

variable [MeasurableSingletonClass A]

theorem independent_tail [Nonempty A] (w : Word A b) (h : later b V)
    (mV : MeasurableSet V) :
    experiment p b σ (V ∩ wordEvent w) =
      experiment p b σ V * experiment p b σ (wordEvent w) := by
  let z : Path A := Classical.arbitrary _
  let T := (fun u => attach b (z,u)) ⁻¹' V
  have a : attach b ⁻¹' V = univ ×ˢ T := by
    ext ⟨x,y⟩
    change attach b (x,y) ∈ V ↔ x ∈ univ ∧ attach b (z,y) ∈ V
    simp only [mem_univ,true_and]
    apply h
    intro i hi
    simp only [attach,not_lt.mpr hi,if_false]
  have c : attach b ⁻¹' wordEvent w = wordEvent w ×ˢ univ := by
    ext ⟨x,y⟩
    change block 0 b (attach b (x,y)) = w ↔ block 0 b x = w ∧ y ∈ univ
    rw [before_attach]
    simp
  have e : attach b ⁻¹' (V ∩ wordEvent w) = wordEvent w ×ˢ T := by
    rw [preimage_inter,a,c]
    ext x
    simp [and_comm]
  have g : later 0 (V ∩ wordEvent w) := by
    intro x y hi
    exact and_congr (h.zero x y hi) (word_later w x y hi)
  have w₀ := word_measurable w
  rw [g.mass (mV.inter w₀),h.mass mV,(word_later w).mass w₀,right,
    Measure.map_apply (measurable_attach _) (mV.inter w₀),e,
    Measure.map_apply (measurable_attach _) mV,a,
    Measure.map_apply (measurable_attach _) w₀,c,
    Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,
    mul_one,one_mul,mul_comm]

end CutOverlaps.Grid
