import OneStatePair.Alternating

/-!
# A visible cyclic clock with independent bits

This supplies the original law in the three-phase example in the
moving-window note. The clock can have any finite positive period.
We share the Bernoulli process with the alternating example.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
open Alternating (Bit coin noise)

variable {d : ℕ} [NeZero d]
abbrev Letter (d : ℕ) := Fin d × Bit

def mark (i : Fin d) (x : Path Bit) : Path (Letter d) :=
  fun k => (i + (k : Fin d), x k)

theorem mark_m (i : Fin d) : Measurable (mark i) :=
  measurable_pi_lambda _ fun k => measurable_const.prodMk (measurable_pi_apply k)

def phase (i : Fin d) := noise.map (mark i)

instance phase_prob (i : Fin d) : IsProbabilityMeasure (phase i) :=
  Measure.isProbabilityMeasure_map (mark_m _).aemeasurable

def source (d : ℕ) [NeZero d] : Measure (Path (Letter d)) :=
  (d : ℝ≥0∞)⁻¹ • Measure.sum phase

instance source_prob : IsProbabilityMeasure (source d) := by
  constructor
  rw [source,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [measure_univ, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (NeZero.ne d)) (by finiteness)

theorem step (i : Fin d) (x : Path Bit) (k : ℤ) :
    shift k (mark i x) = mark (i + (k : Fin d)) (shift k x) := by
  funext j
  simp only [mark,shift,Int.cast_add,add_assoc,add_comm (j : Fin d)]

theorem shift_phase (i : Fin d) (k : ℤ) :
    (phase i).map (shift k) = phase (i + (k : Fin d)) := by
  have eq : shift k ∘ mark i = mark (i + (k:Fin d)) ∘ shift k := funext fun x => step i x k
  have stationary : noise.map (shift k) = noise := Line.independent_shift coin k
  rw [phase,Measure.map_map (measurable_shift _) (mark_m _),eq,
    ← Measure.map_map (mark_m _) (measurable_shift _),stationary]
  rfl

theorem stationary : MeasurePreserving (shift 1) (source d) (source d) := by
  refine ⟨measurable_shift _,?_⟩
  ext B m
  rw [Measure.map_apply (measurable_shift _) m,source,Measure.smul_apply,
    Measure.smul_apply,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  congr 1
  apply Eq.trans _ ((Equiv.addRight (1 : Fin d)).tsum_eq (fun i => phase i B))
  exact tsum_congr fun i => by
    rw [← Measure.map_apply (measurable_shift _) m,shift_phase,Int.cast_one]
    rfl

/-- Invariant events are already trivial on each phase by the Bernoulli
shift at the period. A unit shift gives them equal mass on all phases. -/
theorem source_ergodic : Ergodic (shift 1) (source d) := by
  refine ⟨stationary,⟨?_⟩⟩
  intro E m inv
  have power (B : Set (Path (Letter d))) (stable : shift 1 ⁻¹' B = B) (k : ℕ) :
      shift (k:ℤ) ⁻¹' B = B := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,shift_add,preimage_comp,stable,ih]
  have pre : shift (d:ℤ) ⁻¹' (mark (0:Fin d) ⁻¹' E) = mark (0:Fin d) ⁻¹' E := by
    have comm : mark (0:Fin d) ∘ shift (d:ℤ) = shift (d:ℤ) ∘ mark (0:Fin d) := by
      funext x
      rw [Function.comp_apply,Function.comp_apply,step,Int.cast_natCast,Fin.natCast_self,add_zero]
    rw [← preimage_comp,comm,preimage_comp,power E inv]
  have erg : Ergodic (shift (d:ℤ)) noise :=
    (Line.bernoulli coin).ergodic (by exact_mod_cast NeZero.ne d)
  have lift (B : Set (Path (Letter d))) (mb : MeasurableSet B)
      (stable : shift 1 ⁻¹' B = B) (null : noise (mark (0:Fin d) ⁻¹' B) = 0) :
      source d B = 0 := by
    have vanish : Measure.sum (phase (d := d)) B = 0 := by
      apply Measure.sum_apply_eq_zero.mpr
      intro i
      have move : (phase (0:Fin d)).map (shift i.val) = phase i := by
        rw [shift_phase,Int.cast_natCast,zero_add,Fin.cast_val_eq_self]
      rw [← move,Measure.map_apply (measurable_shift _) mb,power B stable,
        phase,Measure.map_apply (mark_m _) mb,null]
    rw [source,Measure.smul_apply,vanish,smul_zero]
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ]
  exact (erg.toPreErgodic.measure_self_or_compl_eq_zero
    (m.preimage (mark_m (0:Fin d))) pre).imp (lift E m inv)
    (lift Eᶜ m.compl (by rw [preimage_compl,inv]))

/-- Joining independent noise paths with the same mark at the cut
leaves each component unchanged. -/
theorem splice_phase (i : Fin d) : joint (phase i) 0 = phase i := by
  have eq : splice 0 ∘ Prod.map (mark i) (mark i) = mark i ∘ splice 0 := by
    funext z j
    by_cases h : j < 0 <;> simp [Function.comp_apply,mark,splice,h]
  have iid : joint noise 0 = noise := Line.independent_splice coin 0
  rw [joint,phase,Measure.map_prod_map noise noise (mark_m i) (mark_m i),
    Measure.map_map (measurable_splice _) ((mark_m i).prodMap (mark_m i)),eq,
    ← Measure.map_map (mark_m _) (measurable_splice _)]
  exact congrArg (Measure.map (mark i)) iid

theorem phase_ac (i : Fin d) : phase i ≪ source d :=
  (Measure.absolutelyContinuous_of_le (Measure.le_sum phase i)).smul_right
    (ENNReal.inv_ne_zero.mpr (by finiteness))

theorem source_ac : source d ≪ joint (source d) 0 := by
  have part (i : Fin d) : phase i ≪ joint (source d) 0 := by
    have h := phase_ac i
    rw [← splice_phase i]
    exact (h.prod h).map (measurable_splice 0)
  have all : Measure.sum (phase (d:=d)) ≪ joint (source d) 0 :=
    fun _ zero => Measure.sum_apply_eq_zero.mpr fun i => part i zero
  exact all.smul_left _

def law (d : ℕ) [NeZero d] : Law (Letter d) where
  μ := source d
  prob := source_prob
  erg := source_ergodic
  ac := source_ac

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
end


/-!
# Conditional laws at the two ends of a word on a cyclic clock

The past and the future both read the current phase. Once it is fixed
they share no further information. We use the original maximal common
state, without presupposing a choice of its labels.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
open Alternating (Bit coin noise)

variable {d : ℕ} [NeZero d]

private theorem on_phase {P : Path (Letter d) → Prop}
    (h : ∀ᵐ x ∂(law d).μ, P x) (i : Fin d) :
    ∀ᵐ x ∂noise, P (mark i x) := by
  apply ae_of_ae_map (mark_m i).aemeasurable
  exact (phase_ac i).ae_le h

private theorem fixed (i : Fin d) :
    ∃ a : ℕ, ∀ᵐ x ∂noise, (law d).state (mark i x) = a := by
  let p := law d
  have agree := on_phase p.agree i
  have glued : ∀ᵐ x ∂joint noise 0, p.state (mark i x) = p.right (future (mark i x)) := by
    rw [show joint noise 0 = noise from Line.independent_splice coin 0]
    exact agree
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
  filter_upwards [agree,hx] with y hy h
  exact hy.trans h.symm

/-- State names need not be consecutive integers. -/
theorem phases (d : ℕ) [NeZero d] :
    ∃ F : Fin d → ℕ, Function.Injective F ∧
      ∀ i, ∀ᵐ x ∂noise, (law d).state (mark i x) = F i := by
  let left : Stream (Letter d) → Fin d := fun z => (z 0).1 + 1
  let right : Stream (Letter d) → Fin d := fun z => (z 0).1
  have ml : Measurable left :=
    (measurable_of_countable (fun a : Letter d => a.1 + 1)).comp (measurable_pi_apply 0)
  have mr : Measurable right := (measurable_pi_apply 0).fst
  have read (i : Fin d) (x : Path Bit) : left (past (mark i x)) = i := by
    change i + ((-(0:ℤ)-1 : ℤ) : Fin d) + 1 = i
    simp [add_assoc]
  have common : ∀ᵐ x ∂(law d).μ, left (past x) = right (future x) := by
    apply Measure.ae_smul_measure
    apply Measure.ae_sum_iff.mpr
    intro i
    apply (ae_map_iff (mark_m i).aemeasurable
      (measurableSet_eq_fun (ml.comp past_m) (mr.comp future_m))).mpr
    refine ae_of_all _ fun x => ?_
    simp only [Function.comp_apply,read]
    simp [right,mark]
  obtain ⟨g,recover⟩ := (law d).factor ml mr common
  choose F hF using (fixed (d:=d))
  refine ⟨F,Function.LeftInverse.injective (g:=g) ?_,hF⟩
  intro i
  obtain ⟨x,hx,hi⟩ := ((on_phase recover i).and (hF i)).exists
  rw [←hi,←hx,read]

variable {F : Fin d → ℕ} (inj : Function.Injective F)
    (ph : ∀ i, ∀ᵐ x ∂noise, (law d).state (mark i x) = F i)

include ph in
theorem ends (i : Fin d) (m : ℕ) : ∀ᵐ x ∂noise, (law d).state (mark i x) = F i ∧
    (law d).state (shift m (mark i x)) = F (i + (m:Fin d)) := by
  have move : MeasurePreserving (shift m) noise noise :=
    ⟨measurable_shift _,Line.independent_shift coin m⟩
  filter_upwards [ph i,move.quasiMeasurePreserving.ae (ph (i+(m:Fin d)))] with x a b
  rw [step,Int.cast_natCast]
  exact ⟨a,b⟩

include ph inj

private theorem slice (k i j : Fin d) (m : ℕ) :
    (phase k).restrict (edge (law d) (F i) (F j) m) =
      if k = i ∧ k + (m:Fin d) = j then phase k else 0 := by
  have h : ∀ᵐ x ∂phase k, (law d).state x = F k ∧
      (law d).state (shift m x) = F (k + (m:Fin d)) :=
    (ae_map_iff (mark_m k).aemeasurable
      (edge_m (law d) (F k) (F (k+(m:Fin d))) m)).mpr (ends ph k m)
  split
  · rename_i yes
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [h] with x hx
    exact ⟨hx.1.trans (congrArg F yes.1),hx.2.trans (congrArg F yes.2)⟩
  rename_i no
  apply Measure.restrict_eq_zero.mpr
  suffices ∀ᵐ x ∂phase k, x ∉ edge (law d) (F i) (F j) m by
    simpa using ae_iff.mp this
  filter_upwards [h] with x hx
  intro y
  exact no ⟨inj (hx.1.symm.trans y.1),inj (hx.2.symm.trans y.2)⟩

theorem row_measure (i j : Fin d) (m : ℕ) :
    (law d).μ.restrict (edge (law d) (F i) (F j) m) =
      if i + (m:Fin d) = j then (d:ℝ≥0∞)⁻¹ • phase i else 0 := by
  rw [show (law d).μ = source d from rfl,source,Measure.restrict_smul,
    Measure.restrict_sum_of_countable]
  ext B
  rw [Measure.smul_apply,Measure.sum_apply_of_countable,tsum_eq_single i]
  · rw [slice inj ph]
    by_cases ok : i + (m:Fin d) = j <;> simp [ok]
  intro k ne
  simp [slice inj ph,ne]

theorem row_mass (i j : Fin d) (m : ℕ) :
    (law d).μ (edge (law d) (F i) (F j) m) =
      if i + (m:Fin d) = j then (d:ℝ≥0∞)⁻¹ else 0 := by
  rw [←Measure.restrict_apply_univ,row_measure inj ph]
  split <;> simp

theorem condition (i : Fin d) (m : ℕ) :
    ProbabilityTheory.cond (law d).μ (edge (law d) (F i) (F (i+(m:Fin d))) m) = phase i := by
  rw [ProbabilityTheory.cond,row_mass inj ph,row_measure inj ph,if_pos rfl,if_pos rfl,
    inv_inv,smul_smul,ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne d)
      (by finiteness),one_smul]

theorem mass (i j : Fin d) (m : ℕ) :
    Rows.mass (law d) (F i) (F j) m = if i + (m:Fin d) = j then (1:ℝ)/d else 0 := by
  unfold Rows.mass Measure.real
  rw [row_mass inj ph]
  split <;> simp [one_div]

theorem marginal (i : Fin d) : (law d).μ.real ((law d).cell (F i)) = 1/(d:ℝ) := by
  have h := mass inj ph i i 0
  have e : edge (law d) (F i) (F i) 0 = (law d).cell (F i) := by simp [edge,Law.cell]
  simpa [Rows.mass,e] using h

theorem active (i : Fin d) : F i ∈ (law d).active := by
  have h : 0 < (law d).μ.real ((law d).cell (F i)) := by
    rw [marginal inj ph]
    exact one_div_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  exact (ENNReal.toReal_pos_iff.mp h).1.ne'

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
end
