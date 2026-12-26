import CutOverlaps.JunctionObservations
import CutOverlaps.SharedReading

/-! Charge only the ambiguity of the natural label after the
projected point is known. Keep the auxiliary point grid in the
joint report so that its entropy cancels. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report

variable {A E : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]
variable {S : Similarities A E} {p : Law A} {W : Submodule ℝ E}
variable {μ : Measure (Path A)} [IsProbabilityMeasure μ]
variable {n k : ℕ} {ε β : ℝ} {O R : Cells (Path A)}
variable {w : Path A → Word A n}

open Similarities
variable [Nonempty A]

theorem label_given_point (data : IntegrableWords p S) {R : ℝ} (r : 0 ≤ R)
    (h : ∀ x, ‖S.Y x‖ ≤ R) (W : Submodule ℝ E) (n : ℕ) :
    (Conditional.given p.μ (S.project_m W)).entropy (S.label W n) * Real.log 2 ≤
      S.scaleCost p n + S.fee p p.μ R n := by
  let Y := Conditional.given p.μ (S.project_m W)
  let t := S.precision p n
  let grid := Mesh.read (S.project_m W) t
  let X := (S.scaleLabel n).pair grid
  let pred := fun z : List A × Mesh.Index E => (Trip.factor S.ρ z.1)⁻¹ • Mesh.center t z.2
  let G := fun z : List A × Mesh.Index E => S.deviation p n z.1
  have e : (fun x => G (X x)) = (fun x => S.deviation p n (chunk n x)) := by
    funext x
    exact S.scalar_error p n _
  have ig : Integrable (fun x => G (X x)) p.μ := e.symm ▸ data.deviation_integrable n
  have a : ∀ᵐ x ∂p.μ, dist (S.mark W n x) (pred (X x)) ≤
      (R+Mesh.width E) * Real.exp (G (X x)) * Real.exp (-0) := by
    filter_upwards with x
    rw [show G (X x) = _ from congrFun e x]
    change dist _ ((Trip.factor S.ρ (S.scalar (chunk n x)))⁻¹ •
      Mesh.center t (Mesh.key t (S.project W x))) ≤ _
    rw [S.scalar_value]
    exact Mesh.offset_of_point (Trip.factor_pos S.pos _) r (offset_error h W n x) t
  have b := combined (data.scalar_finite n) (data.grid_finite W t)
  have q := Mesh.error_price (S.mark_m W n) (add_nonneg r (Mesh.width_pos E).le)
    b.1 pred G (fun _ => abs_nonneg _) ig a
  have f := finer (Y := (S.label W n).pair grid) q.1 (ae_of_all _ fun _ => ae_of_all _ fun _ z =>
    congrArg (fun w => ((w.1.1,w.2),w.1.2)) z)
  have j := (mul_le_mul_of_nonneg_right f.2 log_two_pos.le).trans q.2
  change Report.H p.μ ((S.label W n).pair grid) * Real.log 2 ≤ Report.H p.μ X * Real.log 2 +
    (_ + (Module.finrank ℝ E:ℝ) * ∫ x, G (X x) ∂p.μ) at j
  rw [e] at j
  have d := Y.observe (S.label W n) grid (label_finite (WordInfo.finite data.paid n) _)
    (data.grid_finite W t) (fun _ _ z => congrArg (Mesh.key t) z)
  have joint := (mul_le_mul_of_nonneg_right d log_two_pos.le).trans j
  have full := (mul_le_mul_of_nonneg_right b.2 log_two_pos.le)
  change Report.H p.μ X * Real.log 2 ≤ (Report.H p.μ (S.scaleLabel n) +
    Report.H p.μ grid) * Real.log 2 at full
  change Y.entropy (S.label W n) * Real.log 2 ≤
    Report.H p.μ (S.scaleLabel n) * Real.log 2 + S.fee p p.μ R n
  unfold Similarities.fee
  linarith only [joint,full]

end CutOverlaps.History.Junction.Ledger
end

/-! A common sublinear allowance in bits. The projected-point
information and the natural-label entropy have the same slope. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report

variable {A E : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]
variable {S : Similarities A E} {p : Law A} {W : Submodule ℝ E}
variable {μ : Measure (Path A)} [IsProbabilityMeasure μ]
variable {n k : ℕ} {ε β : ℝ} {O R : Cells (Path A)}
variable {w : Path A → Word A n}

variable [Nonempty A]

def allowance (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (R : ℝ) (n : ℕ) :=
  (S.information p W n - S.label_cost p.μ W n +
    (S.scaleCost p n + S.fee p p.μ R n)) / Real.log 2 + 2

theorem allowance_limit (data : IntegrableWords p S) (stable : S.stable p W) (R : ℝ) :
    Tendsto (fun n : ℕ => allowance p S W R n / n) atTop (𝓝 0) := by
  have l := (((data.mutual_rate stable).sub (data.natural stable)).add
    (data.scalar_limit.add (data.fee_limit R))).div_const (Real.log 2)
  have s := l.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  simp only [sub_self,add_zero,zero_div] at s
  apply s.congr'
  filter_upwards with n
  symm
  rw [allowance,add_div,div_right_comm]
  congr 2
  rw [add_div,sub_div,add_div]

theorem allowance_covers (data : IntegrableWords p S) {R : ℝ} (r : 0 ≤ R)
    (h : ∀ x, ‖S.Y x‖ ≤ R) (W : Submodule ℝ E) (n : ℕ) :
    H p.μ (reading A n) - (Conditional.given p.μ (S.project_m W)).entropy (reading A n) -
      H p.μ (S.label W n) + (Conditional.given p.μ (S.project_m W)).entropy (S.label W n) +
      2 ≤ allowance p S W R n := by
  rw [allowance]
  apply add_le_add_left
  apply (le_div_iff₀ log_two_pos).mpr
  rw [Similarities.information,Similarities.label_cost]
  linarith only [label_given_point data r h W n]

end CutOverlaps.History.Junction.Ledger
end

/-! A two-sided entropy comparison for countable observations.
The two negative terms in conditional mutual information each
contribute at most one bit. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {Ω I J T U : Type*} [MeasurableSpace Ω]
variable {μ ν τ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {P : ℝ}
variable {X : Report Ω I} {Z : Report Ω J} {O : Report Ω T}
variable [Countable I] [Countable J] [Countable T]

theorem join_lower (c : FiniteCost μ X) (pos : 0 < P) (ub : P < 1)
    (eq : μ = ENNReal.ofReal P • ν + ENNReal.ofReal (1-P) • τ) :
    P * H ν X + (1-P) * H τ X ≤ H μ X := by
  have u : ENNReal.ofReal P • ν ≤ μ := by rw [eq]; exact Measure.le_add_right le_rfl
  have v : ENNReal.ofReal (1-P) • τ ≤ μ := by rw [eq]; exact Measure.le_add_left le_rfl
  have q := sub_pos.mpr ub
  have i := component_finite c pos u
  have j := component_finite c q v
  have e : H μ X = P * (∫ x, info μ X x ∂ν) + (1-P) * (∫ x, info μ X x ∂τ) := by
    unfold H
    conv_lhs => arg 1; rw [eq]
    rw [integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
      (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal pos.le,ENNReal.toReal_ofReal q.le,smul_eq_mul,smul_eq_mul]
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left (component_cost c pos u).2 pos.le)
    (mul_le_mul_of_nonneg_left (component_cost c q v).2 q.le)

def counted (μ : Measure Ω) (X : Report Ω I) (O : Report Ω T) (Z : Report Ω J) :=
  H μ (X.pair Z) - H μ Z - (H μ (X.pair (Z.pair O)) - H μ (Z.pair O))

theorem mixture_counted (cx : FiniteCost μ X) (co : FiniteCost μ O) (cz : FiniteCost μ Z)
    (pos : 0 < P) (ub : P < 1) (eq : μ = ENNReal.ofReal P • ν + ENNReal.ofReal (1-P) • τ) :
    P * counted ν X O Z + (1-P) * counted τ X O Z ≤ counted μ X O Z + 2 := by
  have pair := (combined cz co).1
  unfold counted
  linarith only [join_lower (combined cx cz).1 pos ub eq,join_price cz pos ub eq,
    join_price (combined cx pair).1 pos ub eq,join_lower pair pos ub eq]

end CutOverlaps.History.Junction.Ledger
end

/-! Countable observations allow a conditional reading directly.
Only the base space must be standard Borel. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {Ω I J T U : Type*} [MeasurableSpace Ω]
variable {μ ν τ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {P : ℝ}
variable {X : Report Ω I} {Z : Report Ω J} {O : Report Ω T}
variable [Countable I] [Countable J] [Countable T]

variable [Nonempty Ω] [StandardBorelSpace Ω]

def after (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Report Ω J) :
    Conditional μ Z.read := by
  letI : MeasurableSpace J := ⊤
  letI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  exact Conditional.given μ (Z.measurable id)

theorem after_chain (cx : FiniteCost μ X) (cz : FiniteCost μ Z) :
    H μ (X.pair Z) = H μ Z + (after μ Z).entropy X :=
  (Conditional.plain μ).chain (after μ Z) X Z cx cz (fun _ _ => by simp)

theorem counted_nonnegative (cx : FiniteCost μ X) (co : FiniteCost μ O)
    (cz : FiniteCost μ Z) : 0 ≤ counted μ X O Z := by
  have a : (after μ (Z.pair O)).entropy X ≤ (after μ Z).entropy X := by
    apply Conditional.refine _ _ _ cx
    filter_upwards [(after μ (Z.pair O)).fibre] with x hx
    exact hx.mono fun _ h => congrArg Prod.fst h
  rw [counted,after_chain cx cz,after_chain cx (combined cz co).1]
  linarith only [a]

theorem component_counted (cx : FiniteCost μ X) (co : FiniteCost μ O) (cz : FiniteCost μ Z)
    (pos : 0 < P) (ub : P < 1) (dom : ENNReal.ofReal P • ν ≤ μ) :
    P * counted ν X O Z ≤ counted μ X O Z + 2 := by
  obtain ⟨τ,prob,eq⟩ := Views.split_component pos ub dom
  have h : ENNReal.ofReal (1-P) • τ ≤ μ := by rw [eq]; exact Measure.le_add_left le_rfl
  have q := sub_pos.mpr ub
  have a := counted_nonnegative (component_cost cx q h).1 (component_cost co q h).1
    (component_cost cz q h).1
  exact (le_add_of_nonneg_right (mul_nonneg q.le a)).trans (mixture_counted cx co cz pos ub eq)

theorem bounded_counted (cx : FiniteCost μ X) (co : FiniteCost μ O) (cz : FiniteCost μ Z)
    (dom : ν ≤ (128:ℝ≥0∞) • μ) :
    counted ν X O Z ≤ 128 * (counted μ X O Z + 2) := by
  have h : ENNReal.ofReal (128:ℝ)⁻¹ • ν ≤ μ := by
    refine Measure.le_iff.mpr fun T _ => ?_
    have h := dom T
    rw [Measure.smul_apply,smul_eq_mul] at h
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 128),
      ENNReal.ofReal_ofNat]
    refine (mul_le_mul_of_nonneg_left h (zero_le _)).trans ?_
    rw [←mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]
  have a := component_counted cx co cz (by norm_num) (by norm_num) h
  exact (inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 128)).mp a

end CutOverlaps.History.Junction.Ledger
end

/-! Almost everywhere agreement of countable observations with
finite histories. The partition need not be finite under a different
law, so the comparison is made before changing measures. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {Ω I J T U : Type*} [MeasurableSpace Ω]
variable {μ ν τ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {P : ℝ}
variable {X : Report Ω I} {Z : Report Ω J} {O : Report Ω T}
variable [Countable I] [Countable J] [Countable T]

variable {C D R : Cells Ω}

def Reads (μ : Measure Ω) (C : Cells Ω) (X : Report Ω I) :=
  ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, y ∈ C.atPoint x ↔ X y = X x

omit [Countable I] [Countable J] [IsProbabilityMeasure μ] in
theorem Reads.pair (c : Reads μ C X) (d : Reads μ D Z) :
    Reads μ (C.pair D) (X.pair Z) := by
  filter_upwards [c,d] with x hx dx
  filter_upwards [hx,dx] with y hy dy
  exact (and_congr hy dy).trans (Prod.mk.injEq _ _ _ _).to_iff.symm

omit [Countable I] in
theorem Reads.price (c : Reads μ C X) :
    entropy μ univ C (blank Ω) = H μ X := by
  rw [entropy,setIntegral_univ,H]
  apply integral_congr_ae
  filter_upwards [c] with x hx
  have a : μ (C.atPoint x) = μ (X.fibre (X x)) :=
    measure_congr (hx.mono (fun _ hy => propext hy))
  simp only [score,pointCost,pair_unit,blank_at,univ_inter,probReal_univ,
    show bits 1 = 0 by simp [bits],sub_zero]
  exact congrArg (fun t : ℝ≥0∞ => bits t.toReal) a

omit [Countable I] [Countable J] in
theorem Reads.conditional (c : Reads μ C X) (d : Reads μ D Z) :
    entropy μ univ C D = H μ (X.pair Z) - H μ Z := by
  have h := Dictionary.Shared.chain μ D C (blank Ω)
  rw [pair_unit,Cells.pair_comm D C,(c.pair d).price,d.price] at h
  exact (eq_sub_iff_add_eq').mpr h.symm

omit [Countable I] [Countable J] [Countable T] in
theorem Reads.cmi (c : Reads μ C X) (d : Reads μ D O) (r : Reads μ R Z) :
    Cells.cmi μ C D R = counted μ X O Z := by
  rw [Cells.cmi,counted,c.conditional r,c.conditional (r.pair d)]

end CutOverlaps.History.Junction.Ledger
end

/-! Data processing through a point and one supplementary
countable report. Only pointwise determination is required;
the output report may discard arbitrary features of the point. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {Ω I J T U : Type*} [MeasurableSpace Ω]
variable {μ ν τ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {P : ℝ}
variable {X : Report Ω I} {Z : Report Ω J} {O : Report Ω T}
variable [Countable I] [Countable J] [Countable T]

variable [Nonempty Ω] [StandardBorelSpace Ω]
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {Y : Ω → E}
variable [Countable U] {G : Report Ω U}

theorem channel_bound (K : Conditional μ Y) (m : Measurable Y)
    (cx : FiniteCost μ X) (co : FiniteCost μ O) (cz : FiniteCost μ Z)
    (cg : FiniteCost μ G) (captured : ∀ x y, X y = X x → Z y = Z x)
    (channel : ∀ x y, G y = G x → Y y = Y x → O y = O x) :
    counted μ X O Z ≤ H μ X - K.entropy X - H μ Z + K.entropy Z + H μ G := by
  letI : MeasurableSpace J := ⊤
  letI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  letI := upgradeStandardBorel E
  letI := upgradeStandardBorel J
  let U := fun x => (Y x,Z x)
  have mu : Measurable U := m.prodMk (Z.measurable id)
  let L := Conditional.given μ mu
  have c := K.chain L X Z cx cz (fun _ _ => by simp only [U,Prod.mk.injEq])
  have a := (K.pair_left X Z cx cz).trans_eq c
  have b := L.decode_ae (after μ (Z.pair O)) X G mu cx cg
    (show ∀ᵐ _ : Ω ∂μ, True from Eventually.of_forall fun _ => trivial)
    (fun x y _ _ h g => Prod.ext (Prod.mk.inj h).2 (channel x y g (Prod.mk.inj h).1))
  have f := (finer (Y := X.pair Z) cx (Eventually.of_forall fun x => Eventually.of_forall
    fun y eq => Prod.ext eq (captured x y eq))).2
  rw [counted,after_chain cx (combined cz co).1]
  linarith only [a,b,f]

end CutOverlaps.History.Junction.Ledger
end

/-! Every actual finite observation is a finite-valued report,
including any zero-mass atoms. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {Ω I J T U : Type*} [MeasurableSpace Ω]
variable {μ ν τ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {P : ℝ}
variable {X : Report Ω I} {Z : Report Ω J} {O : Report Ω T}
variable [Countable I] [Countable J] [Countable T]

def atom (O : Cells Ω) (x : Ω) : ↥O.parts :=
  ⟨O.atPoint x,O.finite.mem_toFinset.mpr (mem_range_self _)⟩

theorem atom_eq (O : Cells Ω) (x : Ω) (a : ↥O.parts) :
    atom O x = a ↔ x ∈ a.val := by
  rw [Subtype.ext_iff]
  change O.atPoint x = a.val ↔ _
  exact ⟨fun h => h ▸ O.mem x, O.eq_of_mem a.property⟩

def observer (O : Cells Ω) : Report Ω ↥O.parts where
  read := atom O
  row a := by
    have eq : {x | atom O x = a} = a.val := Set.ext fun x => atom_eq O x a
    rw [eq]
    exact O.part_meas a.property

theorem observer_eq (O : Cells Ω) (x y : Ω) :
    observer O y = observer O x ↔ y ∈ O.atPoint x := atom_eq O y (atom O x)

theorem observer_reads (μ : Measure Ω) (O : Cells Ω) : Reads μ O (observer O) :=
  Eventually.of_forall fun x => Eventually.of_forall fun y => (observer_eq O x y).symm

theorem observer_finite (μ : Measure Ω) [IsProbabilityMeasure μ] (O : Cells Ω) :
    FiniteCost μ (observer O) := by
  obtain ⟨x,_⟩ := (show ∀ᵐ _ : Ω ∂μ, True from Eventually.of_forall fun _ => trivial).exists
  haveI : Nonempty ↥O.parts := ⟨atom O x⟩
  exact (Report.uniform μ (observer O)).1

theorem smaller_history {W O R Z : Cells Ω} (reads : W.refines R) (contains : R.refines Z) :
    cmi μ W O R ≤ cmi μ W O Z := by
  have a := cmi_given (X := W) (Y := O) μ ((snd Z W).trans reads)
  rwa [Cells.pair_comm Z R,absorbed contains] at a

end CutOverlaps.History.Junction.Ledger
end

/-! On the sample the actual prefix and its natural label
are finite observations almost surely. Pass to the full path law
only after expressing the information with the genuine reports. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {A E : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]
variable {S : Similarities A E} {p : Law A} {W : Submodule ℝ E}
variable {μ : Measure (Path A)} [IsProbabilityMeasure μ]
variable {n k : ℕ} {ε β : ℝ} {O R : Cells (Path A)}
variable {w : Path A → Word A n}

omit [IsProbabilityMeasure μ] in
theorem reads_word (m : Measurable w) (l : (Set.range w).Finite)
    (agree : w =ᵐ[μ] block 0 n) :
    Reads μ (labels m l id) (reading A n) := by
  filter_upwards [agree] with x hx
  filter_upwards [agree] with y hy
  change w y = w x ↔ chunk n y = chunk n x
  rw [hy,hx,←Scheme.letters,←Scheme.letters]
  exact List.ofFn_injective.eq_iff.symm

omit [IsProbabilityMeasure μ] in
theorem reads_natural (m : Measurable w) (l : (Set.range w).Finite)
    (agree : w =ᵐ[μ] block 0 n) (S : Similarities A E) (W : Submodule ℝ E) :
    Reads μ (labels m l (natural S W)) (S.label W n) := by
  rw [←natural_report]
  filter_upwards [agree] with x hx
  filter_upwards [agree] with y hy
  rw [labels_at,hy,hx]
  rfl

variable [Nonempty A]

theorem sample_info (data : IntegrableWords p S)
    (dom : μ ≤ (128:ℝ≥0∞) • p.μ)
    (m : Measurable w) (l : (Set.range w).Finite)
    (agree : w =ᵐ[μ] block 0 n)
    (word : (labels m l id).refines R)
    (root : R.refines (labels m l (natural S W))) :
    cmi μ (labels m l id) O R ≤
      128 * (counted p.μ (reading A n) (observer O) (S.label W n) + 2) := by
  refine (smaller_history word root).trans ?_
  rw [(reads_word m l agree).cmi (observer_reads μ O) (reads_natural m l agree S W)]
  have c := WordInfo.finite data.paid n
  exact bounded_counted c (observer_finite p.μ O) (Similarities.label_finite c W) dom

end CutOverlaps.History.Junction.Ledger
end

/-! The supplementary observation is any finite number of
following letters. Their entropy is charged under the original
stationary law, before restricting the target. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {A E : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]
variable {S : Similarities A E} {p : Law A} {W : Submodule ℝ E}
variable {μ : Measure (Path A)} [IsProbabilityMeasure μ]
variable {n k : ℕ} {ε β : ℝ} {O R : Cells (Path A)}
variable {w : Path A → Word A n}

def following (A : Type*) [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (n k : ℕ) := (reading A k).pull (measurable_shift n)

theorem following_read (n k : ℕ) (x : Path A) :
    following A n k x = List.ofFn (block n k x) := by
  change chunk k (shift n x) = _
  rw [←Scheme.letters]
  apply congrArg List.ofFn
  funext i
  simp [block,shift,add_comm]

theorem following_price (c : FiniteCost p.μ (letter A)) (n k : ℕ) :
    FiniteCost p.μ (following A n k) ∧ H p.μ (following A n k) ≤ k * H p.μ (letter A) := by
  refine ⟨cost_pull (p.moves n) (WordInfo.finite c k),?_⟩
  rw [following,h_pull (p.moves n)]
  have h := (WordInfo.length_cost (fun _ => H p.μ (letter A))
    (fun i => cost_pull (p.moves i) c) (fun i => (h_pull (p.moves i) (letter A)).le) k).2
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h

variable [Nonempty A]

theorem point_cost (data : IntegrableWords p S) (W : Submodule ℝ E) (n k : ℕ)
    (channel : ∀ x y, block n k y = block n k x →
      S.project W y = S.project W x → y ∈ O.atPoint x) :
    counted p.μ (reading A n) (observer O) (S.label W n) ≤
      H p.μ (reading A n) - (Conditional.given p.μ (S.project_m W)).entropy (reading A n) -
        H p.μ (S.label W n) + (Conditional.given p.μ (S.project_m W)).entropy (S.label W n) +
          k * H p.μ (letter A) := by
  have c := WordInfo.finite data.paid n
  have t := following_price data.paid n k
  refine le_trans ?_ (add_le_add le_rfl t.2)
  refine channel_bound _ (S.project_m W) c (observer_finite _ _) (Similarities.label_finite c W)
    t.1 ?_ ?_
  · intro x y eq
    exact congrArg (fun u => (S.scalar u, Mesh.key 0 (S.offset W u))) eq
  intro x y eq h
  rw [following_read,following_read] at eq
  exact (observer_eq O x y).mpr (channel x y (List.ofFn_injective eq) h)

end CutOverlaps.History.Junction.Ledger
end

/-! A short suffix and a vanishing allowance, with all
thresholds chosen independently of the observation. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {Ω I J T U : Type*} [MeasurableSpace Ω]
variable {μ ν τ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {P : ℝ}
variable {X : Report Ω I} {Z : Report Ω J} {O : Report Ω T}
variable [Countable I] [Countable J] [Countable T]

variable {a : ℕ → ℝ} {h ε : ℝ}

theorem suffix_tolerance (limit : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 0))
    (pe : 0 < ε) (h : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ β*n →
      32 * (128 * (a n + k*h)) ≤ ε*n := by
  let δ := ε/8192
  have pd : 0 < δ := by unfold δ; positivity
  let β := δ/(|h|+1)
  have pb : 0 < β := by unfold β; positivity
  have ph : β * |h| ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) pb.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨β,pb,?_⟩
  filter_upwards [limit.eventually_lt_const pd,eventually_gt_atTop 0] with n small hn
  intro k hk
  have u := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp small
  have v : k*h ≤ δ*n := by
    calc
      _ ≤ k * |h| := mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ β*n * |h| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ = β * |h| * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ph (Nat.cast_nonneg _)
  unfold δ at u v
  linarith only [u,v]

end CutOverlaps.History.Junction.Ledger
end

/-! The entire observation, including a sufficiently short
following block, is charged only once under the dominated law.
No cost depends on the number of subsequent tests. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report Cells

variable {A E : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]
variable {S : Similarities A E} {p : Law A} {W : Submodule ℝ E}
variable {μ : Measure (Path A)} [IsProbabilityMeasure μ]
variable {n k : ℕ} {ε β : ℝ} {O R : Cells (Path A)}
variable {w : Path A → Word A n}

variable [Nonempty A]

theorem budget (data : IntegrableWords p S) (stable : S.stable p W) (pe : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {k : ℕ} {μ : Measure (Path A)} [IsProbabilityMeasure μ]
        {w : Path A → Word A n} {O R : Cells (Path A)},
        (k:ℝ) ≤ β*n → μ ≤ (128:ℝ≥0∞) • p.μ →
        ∀ (m : Measurable w) (l : (Set.range w).Finite),
        w =ᵐ[μ] block 0 n →
        (∀ x y, block n k y = block n k x → S.project W y = S.project W x → y ∈ O.atPoint x) →
        (labels m l id).refines R → R.refines (labels m l (natural S W)) →
        32 * cmi μ (labels m l id) O R ≤ ε*n := by
  obtain ⟨B,pb,h⟩ := data.bounded
  obtain ⟨β,pos,ready⟩ := suffix_tolerance (allowance_limit data stable B) pe (H p.μ (letter A))
  refine ⟨β,pos,?_⟩
  filter_upwards [ready] with n hn
  intro k μ _ w O R short dom m l agree channel word root
  have a := sample_info (O := O) data dom m l agree word root
  have b := point_cost data W n k channel
  have c := allowance_covers data pb.le h W n
  refine le_trans ?_ (hn k short)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine a.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [b,c]

end CutOverlaps.History.Junction.Ledger
end
