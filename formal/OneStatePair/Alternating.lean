import OneStatePair.PairLaw
import CutOverlaps.JunctionWeakTail

/-!
# A stationary alternating source with independent fair bits
-/

/-! ## Marking the two-sided Bernoulli process -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

abbrev Bit := Fin 2
abbrev Letter := Bit × Bit

def coin : Measure Bit := Tail.Digit.flat 2
instance coin_prob : IsProbabilityMeasure coin := Tail.Digit.flat_prob

def noise : Measure (Path Bit) := Line.independent coin
instance noise_prob : IsProbabilityMeasure noise := by unfold noise; infer_instance

def mark (i : Bit) (x : Path Bit) : Path Letter :=
  fun j => (i + (j : Bit), x j)

theorem mark_m (i : Bit) : Measurable (mark i) :=
  measurable_pi_lambda _ fun j => measurable_const.prodMk (measurable_pi_apply j)

def component (i : Bit) := noise.map (mark i)
instance component_prob (i : Bit) : IsProbabilityMeasure (component i) :=
  Measure.isProbabilityMeasure_map (mark_m _).aemeasurable

def source := (2 : ℝ≥0∞)⁻¹ • (component 0 + component 1)

theorem step (i : Bit) (x : Path Bit) (k : ℤ) :
    shift k (mark i x) = mark (i+(k:Bit)) (shift k x) := by
  funext j
  simp only [mark,shift,Int.cast_add,add_assoc,add_comm (j : Bit)]

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end

/-! ## Ergodicity and absolute continuity at every cut -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

instance source_prob : IsProbabilityMeasure source := by
  constructor
  rw [source,Measure.smul_apply,smul_eq_mul,Measure.add_apply,measure_univ,measure_univ,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

/-- Each phase has positive weight in the mixed law. -/
theorem component_ac (i : Bit) : component i ≪ source := by
  unfold source
  apply Measure.AbsolutelyContinuous.smul_right _ (ENNReal.inv_ne_zero.mpr (by finiteness))
  apply Measure.absolutelyContinuous_of_le
  fin_cases i
  · exact Measure.le_add_right le_rfl
  exact Measure.le_add_left le_rfl

/-- A cut between paths of the same phase only splices the independent
noise coordinates. -/
theorem component_joint (i : Bit) (k : ℤ) : joint (component i) k = component i := by
  have eq : splice k ∘ Prod.map (mark i) (mark i) = mark i ∘ splice k := by
    funext z j
    by_cases h : j < k <;> simp [Function.comp_apply,mark,splice,h]
  have noise_cut : joint noise k = noise := Line.independent_splice coin k
  rw [joint,component,Measure.map_prod_map noise noise (mark_m i) (mark_m i),
    Measure.map_map (measurable_splice _) ((mark_m i).prodMap (mark_m i)),eq,
    ← Measure.map_map (mark_m i) (measurable_splice _)]
  exact congrArg (Measure.map (mark i)) noise_cut

theorem source_ac (k : ℤ) : source ≪ joint source k := by
  have part (i : Bit) : component i ≪ joint source k := by
    have h := component_ac i
    rw [← component_joint i k]
    exact (h.prod h).map (measurable_splice k)
  exact ((part 0).add_left (part 1)).smul_left _

theorem component_shift (i : Bit) (k : ℤ) :
    (component i).map (shift k) = component (i + (k:Bit)) := by
  have eq : shift k ∘ mark i = mark (i+(k:Bit)) ∘ shift k := funext fun x => step i x k
  have stationary : noise.map (shift k) = noise := Line.independent_shift coin k
  rw [component,Measure.map_map (measurable_shift _) (mark_m _),eq,
    ← Measure.map_map (mark_m _) (measurable_shift _),stationary]
  rfl

theorem source_preserving : MeasurePreserving (shift 1) source source := by
  refine ⟨measurable_shift _,?_⟩
  rw [source,Measure.map_smul,Measure.map_add _ _ (measurable_shift _),
    component_shift,component_shift,Int.cast_one,zero_add,show (1 : Bit) + 1 = 0 by decide,add_comm]

/-- The two-step shift on a fixed phase is a factor of the two-step
shift on the independent bit process. -/
theorem component_ergodic (i : Bit) : Ergodic (shift 2) (component i) := by
  have two : ((2:ℤ) : Bit) = 0 := by decide
  refine ⟨⟨measurable_shift _,by rw [component_shift,two,add_zero]⟩,⟨?_⟩⟩
  intro E m inv
  have comm : mark i ∘ shift 2 = shift 2 ∘ mark i := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,step,two,add_zero]
  have pre : shift 2 ⁻¹' (mark i ⁻¹' E) = mark i ⁻¹' E := by
    rw [← preimage_comp,comm,preimage_comp,inv]
  have erg : Ergodic (shift 2) noise := (Line.bernoulli coin).ergodic (by norm_num)
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ,component,
    Measure.map_apply (mark_m i) m,Measure.map_apply (mark_m i) m.compl,preimage_compl]
  exact erg.toPreErgodic.measure_self_or_compl_eq_zero (m.preimage (mark_m _)) pre

/-- An invariant event is trivial on the first phase and has the same
probability on the second, since the unit shift exchanges them. -/
theorem source_ergodic : Ergodic (shift 1) source := by
  refine ⟨source_preserving,⟨?_⟩⟩
  intro E m inv
  have twice : shift 2 ⁻¹' E = E := by
    rw [show (2:ℤ) = 1+1 by decide,shift_add,preimage_comp,inv,inv]
  have swap : (component 0).map (shift 1) = component 1 := by
    rw [component_shift,Int.cast_one,zero_add]
  have lift (B : Set (Path Letter)) (mb : MeasurableSet B)
      (stable : shift 1 ⁻¹' B = B) (null : component 0 B = 0) : source B = 0 := by
    have other : component 1 B = 0 := by
      rw [← swap,Measure.map_apply (measurable_shift _) mb,stable,null]
    rw [source,Measure.smul_apply,Measure.add_apply,null,other,add_zero,smul_zero]
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ]
  exact ((component_ergodic 0).toPreErgodic.measure_self_or_compl_eq_zero m twice).imp
    (lift E m inv) (lift Eᶜ m.compl (by rw [preimage_compl,inv]))

def law : Law Letter where
  μ := source
  prob := source_prob
  erg := source_ergodic
  ac := source_ac 0

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end

/-! ## The maximal common state is precisely the phase -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

private theorem on_phase {P : Path Letter → Prop} (h : ∀ᵐ x ∂source, P x) (i : Bit) :
    ∀ᵐ x ∂noise, P (mark i x) := by
  rw [source,Measure.ae_ennreal_smul_measure_iff (by norm_num),ae_add_measure_iff] at h
  apply ae_of_ae_map (mark_m i).aemeasurable
  fin_cases i
  · exact h.1
  · exact h.2

private theorem fixed (p : Law Letter) (eq : p.μ = source) (i : Bit) :
    ∃ a : ℕ, ∀ᵐ x ∂noise, p.state (mark i x) = a := by
  have agree := p.agree
  rw [eq] at agree
  have on_noise := on_phase agree i
  have iid : joint noise 0 = noise := Line.independent_splice coin 0
  have glued : ∀ᵐ x ∂joint noise 0, p.state (mark i x) = p.right (future (mark i x)) := by
    rw [iid]
    exact on_noise
  have independent : ∀ᵐ x ∂noise, ∀ᵐ y ∂noise,
      p.state (mark i x) = p.right (future (mark i y)) := by
    apply Measure.ae_ae_of_ae_prod
      (p := fun z => p.state (mark i z.1) = p.right (future (mark i z.2)))
    filter_upwards [ae_of_ae_map (measurable_splice 0).aemeasurable glued] with z hz
    have left : past (mark i (splice 0 z)) = past (mark i z.1) := by
      funext j
      change mark i (splice 0 z) (-(j:ℤ)-1) = mark i z.1 (-(j:ℤ)-1)
      simp [mark,splice,show -(j:ℤ)-1 < 0 by omega]
    have right : future (mark i (splice 0 z)) = future (mark i z.2) := by
      funext j
      simp [future_at,mark,splice]
    simpa only [Law.state,left,right] using hz
  obtain ⟨x,hx⟩ := independent.exists
  refine ⟨p.state (mark i x),?_⟩
  filter_upwards [on_noise,hx] with y hy h
  exact hy.trans h.symm

theorem phases (p : Law Letter) (eq : p.μ = source) :
    ∃ L : Bit → ℕ, Function.Injective L ∧
      ∀ i : Bit, ∀ᵐ x ∂noise, p.state (mark i x) = L i := by
  let left : Stream Letter → Bit := fun z => (z 0).1 + 1
  let right : Stream Letter → Bit := fun z => (z 0).1
  have ml : Measurable left :=
    (measurable_of_countable (fun a : Letter => a.1 + 1)).comp (measurable_pi_apply 0)
  have mr : Measurable right := (measurable_pi_apply 0).fst
  have read (i : Bit) (x : Path Bit) : left (past (mark i x)) = i := by
    change i + ((-(0:ℤ)-1 : ℤ) : Bit) + 1 = i
    simp [add_assoc]
  have same (i : Bit) : ∀ᵐ x ∂component i, left (past x) = right (future x) := by
    apply (ae_map_iff (mark_m i).aemeasurable
      (measurableSet_eq_fun (ml.comp past_m) (mr.comp future_m))).mpr
    refine ae_of_all _ fun x => ?_
    simp only [Function.comp_apply,read]
    simp [right,mark]
  have common : ∀ᵐ x ∂p.μ, left (past x) = right (future x) := by
    rw [eq,source]
    exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨same 0,same 1⟩) _
  obtain ⟨g,recover⟩ := p.factor ml mr common
  rw [eq] at recover
  choose L hL using fixed p eq
  refine ⟨L,Function.LeftInverse.injective (g:=g) ?_,hL⟩
  intro i
  obtain ⟨x,hx,hi⟩ := ((on_phase recover i).and (hL i)).exists
  rw [←hi,←hx,read]

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end

/-! ## Conditional laws for each length -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

variable {p : Law Letter} {L : Bit → ℕ} (eq : p.μ = source) (inj : Function.Injective L)
    (ph : ∀ i : Bit, ∀ᵐ x ∂noise, p.state (mark i x) = L i)

include ph in
theorem ends (i : Bit) (m : ℕ) : ∀ᵐ x ∂noise, p.state (mark i x) = L i ∧
    p.state (shift m (mark i x)) = L (i + (m:Bit)) := by
  have move : MeasurePreserving (shift m) noise noise :=
    ⟨measurable_shift _, Line.independent_shift coin m⟩
  filter_upwards [ph i,move.quasiMeasurePreserving.ae (ph (i+(m:Bit)))] with x a b
  rw [step,Int.cast_natCast]
  exact ⟨a,b⟩

include ph inj in
theorem slice (k i j : Bit) (m : ℕ) :
    (component k).restrict (edge p (L i) (L j) m) =
      if k = i ∧ k + (m:Bit) = j then component k else 0 := by
  have h : ∀ᵐ x ∂component k, p.state x = L k ∧
      p.state (shift m x) = L (k + (m:Bit)) :=
    (ae_map_iff (mark_m k).aemeasurable
      (edge_m p (L k) (L (k+(m:Bit))) m)).mpr (ends ph k m)
  split
  · rename_i yes
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [h] with x hx
    exact ⟨hx.1.trans (congrArg L yes.1),hx.2.trans (congrArg L yes.2)⟩
  rename_i no
  apply Measure.restrict_eq_zero.mpr
  suffices ∀ᵐ x ∂component k, x ∉ edge p (L i) (L j) m by
    simpa using ae_iff.mp this
  filter_upwards [h] with x hx
  intro y
  exact no ⟨inj (hx.1.symm.trans y.1),inj (hx.2.symm.trans y.2)⟩

include eq inj ph in
theorem row_measure (i j : Bit) (m : ℕ) :
    p.μ.restrict (edge p (L i) (L j) m) =
      if i + (m:Bit) = j then (2:ℝ≥0∞)⁻¹ • component i else 0 := by
  rw [eq,source,Measure.restrict_smul,Measure.restrict_add,
    slice inj ph 0,slice inj ph 1]
  fin_cases i <;> simp

include eq inj ph in
theorem row_mass (i j : Bit) (m : ℕ) :
    p.μ (edge p (L i) (L j) m) =
      if i + (m:Bit) = j then (2:ℝ≥0∞)⁻¹ else 0 := by
  rw [←Measure.restrict_apply_univ,row_measure eq inj ph]
  split <;> simp

include eq inj ph in
theorem condition (i : Bit) (m : ℕ) :
    ProbabilityTheory.cond p.μ (edge p (L i) (L (i + (m:Bit))) m) = component i := by
  rw [ProbabilityTheory.cond,row_mass eq inj ph,row_measure eq inj ph,if_pos rfl,if_pos rfl,
    inv_inv,smul_smul,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_smul]

include eq inj ph in
theorem mass (i j : Bit) (m : ℕ) :
    Rows.mass p (L i) (L j) m = if i + (m:Bit) = j then (1:ℝ)/2 else 0 := by
  unfold Rows.mass Measure.real
  rw [row_mass eq inj ph]
  split <;> simp [one_div]

include eq inj ph in
theorem marginal (i : Bit) : p.μ.real (p.cell (L i)) = 1/2 := by
  have h := mass eq inj ph i i 0
  have e : edge p (L i) (L i) 0 = p.cell (L i) := by simp [edge,Law.cell]
  simpa [Rows.mass,e] using h

include eq inj ph in
theorem active (i : Bit) : L i ∈ p.active := by
  have h : 0 < p.μ.real (p.cell (L i)) := by rw [marginal eq inj ph]; norm_num
  exact (ENNReal.toReal_pos_iff.mp h).1.ne'

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end
