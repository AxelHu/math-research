import CutOverlaps.JunctionJointCost

/-! Each slot has one linear factor throughout the root cell.
This fixes all preceding products as well as the final ratio. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells
open scoped RealInnerProductSpace
variable {A K : Type*} [Fintype K] {s : A → RatioMark K}
variable {F : Plane K} {c : A → Space K}

variable [Nonempty A] {D : Finset (Word A a)} {w z : Word A (t*a)}

theorem slot_read (w : Word A (t*a)) (i : Fin t) :
    slot w i = block 0 a (shift ((i.val*a:ℕ):ℤ) (extend w)) := by
  have e := slot_block (extend w) i a
  rwa [read_extend] at e

theorem slot_key (h : summary s D w = summary s D z) (i : Fin t) :
    sameKey s a (shift ((i.val*a:ℕ):ℤ) (extend w))
      (shift ((i.val*a:ℕ):ℤ) (extend z)) := by
  rw [sameKey,←slot_read,←slot_read]
  exact congrArg Prod.fst (congrFun h i)

theorem slot_factors (v : invariant s F) (still : Still s F) (h : summary s D w = summary s D z) :
    Affine.factors (Record.axis s F) a t w = Affine.factors (Record.axis s F) a t z :=
  funext fun i => (slot_key h i).axis v still

theorem slot_ratio (h : summary s D w = summary s D z) (k : ℕ) (le : k ≤ t) :
    (multiply s (k*a) (extend w)).ratio = (multiply s (k*a) (extend z)).ratio := by
  induction k with
  | zero => rw [zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul,multiply_add,multiply_add]
    exact congrArg₂ (· * ·) (ih (by omega)) (slot_key h ⟨k,le⟩).ratio

theorem slot_action (v : invariant s F) (still : Still s F) (h : summary s D w = summary s D z)
    (u : Space K) :
    perpendicular F (multiply (RatioMark.linear s) (t*a) (extend w) u) =
      perpendicular F (multiply (RatioMark.linear s) (t*a) (extend z) u) := by
  rw [←Record.axis_action v,←Record.axis_action v,
    Affine.preceding _ (slot_factors v still h) t le_rfl]

end CutOverlaps.History.Junction.Ledger
end

/-! Restore the law of all words after an arbitrary fraction of
each spelling has been retained. This inequality applies to every
deterministic report, including an induced affine-map label. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

open Layer
variable (c : WordCode p S N) {ν : Measure (Word A n)} [IsProbabilityMeasure ν] {P : ℝ}

omit [Countable A] [MeasurableSingletonClass A] in
theorem mass_le (h : ENNReal.ofReal P • ν ≤ source p n) : P ≤ 1 := by
  have e := h univ
  rw [Measure.smul_apply,smul_eq_mul,measure_univ,measure_univ,mul_one] at e
  exact ENNReal.ofReal_le_one.mp e

theorem overhead_nn (u : 0 < N) (n : ℕ) : 0 ≤ overhead c n := by
  have cap : 0 ≤ c.cap n := add_nonneg
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg n (α := ℝ)])) c.mean_nn
  have d : 0 ≤ deviation c n := integral_nonneg fun _ => abs_nonneg _
  exact div_nonneg (add_nonneg (div_nonneg cap (Nat.cast_nonneg _))
    (mul_nonneg (log_nn u) d)) log_two_pos.le

variable {I : Type*} [Countable I]

theorem rejoin (u : 0 < N) (cost : FiniteCost p.μ (letter A))
    (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ source p n) (f : Word A n → I) :
    H (source p n) (readout f) / n ≤ P * H ν (readout f) / n + 1 / n +
      ((1-P) * waste c + overhead c n) := by
  rcases (mass_le h).eq_or_lt with e | ub
  · subst P
    rw [ENNReal.ofReal_one,one_smul] at h
    have eq := Measure.eq_of_le_of_measure_univ_eq h (by rw [measure_univ,measure_univ])
    rw [eq,one_mul,sub_self,zero_mul,zero_add]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (overhead_nn c u n)
  obtain ⟨τ,prob,eq⟩ := Views.split_component pos ub h
  have r : ENNReal.ofReal (1-P) • τ ≤ source p n := by
    rw [eq]
    exact Measure.le_add_left le_rfl
  have pv := sub_pos.mpr ub
  have b := word_cost cost n
  have e := join_price (spelling_finer b f).1 pos ub eq
  have j := spelling_finer (component_cost b pv r).1 f
  have d := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j.2 pv.le)
    (Nat.cast_nonneg n)).trans (thinned c u pv r)
  apply (div_le_div_of_nonneg_right e (Nat.cast_nonneg n)).trans
  rw [add_div,add_div,add_right_comm]
  exact add_le_add le_rfl d

end CutOverlaps.History.Junction.Ledger
end

/-! The countable-alphabet fixed-part dictionary on the
actual normalized affine translations. The sample space may
include auxiliary randomness used later in the observation. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells
open scoped RealInnerProductSpace
variable {A K : Type*} [Fintype K] {s : A → RatioMark K}
variable {F : Plane K} {c : A → Space K}

variable [Nonempty A] {D : Finset (Word A a)} {w z : Word A (t*a)}

def entry (s : A → RatioMark K) (c : A → Space K) (F : Plane K)
    (z : Word A (t*a)) (i : Fin t) (u : Word A a) :=
  Record.coords ((multiply s (t*a) (extend z)).ratio⁻¹ •
    Affine.vectors (Record.axis s F) (offsets c F) a t z (i,u))

theorem expansion (v : invariant s F) (still : Still s F)
    (h : summary s D w = summary s D z) :
    (fun j => Record.fixed s c F (t*a) j (extend w)) = ∑ i, entry s c F z i (slot w i) := by
  rw [Record.values v,slot_ratio h t le_rfl,Affine.expansion,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Affine.contribution _ _ (slot_factors v still h) i,entry,slot_read]
  rfl

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {Ω : Type*} [MeasurableSpace Ω] {R : Cells Ω} {f : Ω → Word A (t*a)}

theorem fixed_dictionary (v : invariant s F) (still : Still s F) (c : A → Space K)
    {m : Measurable f} {l : (Set.range f).Finite}
    (given : R.refines (labels m l (summary s D))) :
    Copies.coded R (fun j x => Record.fixed s c F (t*a) j (extend (f x)))
      (Fin (t * (D.card+1))) := by
  refine choices_number (D := D) (choices_code (B := fun x => slot (f x))
    (masks_known given) ?_)
  intro x
  exact ⟨entry s c F (f x),fun y hy => expansion v still
    ((labels_at m l (summary s D) x y).mp (given x hy))⟩

end CutOverlaps.History.Junction.Ledger
end

/-! A finite retained observation controls an arbitrary deterministic
report of all words, with uniform vanishing cost. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

open Layer

def error (c : WordCode p S N) (n : ℕ) := 1 / (n:ℝ) + overhead c n

theorem error_zero (c : WordCode p S N) : Tendsto (error c) atTop (𝓝 0) := by
  have l := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  simpa only [error,add_zero] using l.add (overhead_zero c)

theorem restoration (d : IntegrableWords p S) :
    ∃ (C : ℝ) (e : ℕ → ℝ), 0 ≤ C ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ {n : ℕ} {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → Word A n} {P : ℝ}
        (m : Measurable w) (l : (Set.range w).Finite), 0 < P →
        (ENNReal.ofReal P • μ).map w ≤ source p n → ∀ f : Word A n → I,
        H p.μ ((Scheme.raw A n).post f) / n ≤
          P * Cells.entropy μ univ (labels m l f) (Cells.blank Ω) / n + (1-P)*C + e n := by
  obtain ⟨N,u,⟨c⟩⟩ := d.raw
  refine ⟨waste c,error c,waste_nn c u,error_zero c,?_⟩
  intro n Ω I _ _ μ _ w P m l pos h f
  haveI : IsProbabilityMeasure (μ.map w) := Measure.isProbabilityMeasure_map m.aemeasurable
  rw [Measure.map_smul] at h
  have b := rejoin c u d.paid pos h f
  have q : H p.μ ((Scheme.raw A n).post f) = H (source p n) (readout f) :=
    h_pull (source_map p n) (readout f)
  rw [q,labels_eq,error]
  linarith only [b]

end CutOverlaps.History.Junction.Ledger
end

/-! Choose a finite menu after fixing the block size but before
choosing either the copy count or the retained sample. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

open Layer Cells
variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : Ω → Word A (t*a)} {P : ℝ} {D : Finset (Word A a)}
variable {W R : Cells Ω} {X : J → Ω → ℝ}

theorem menus (c : FiniteCost p.μ (letter A)) (s : A → RatioMark K) (pos : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, 0 < a ∧ ∀ᶠ D : Finset (Word A a) in atTop,
      unit_cost p s D ≤ ε * a := by
  filter_upwards [(key_rate c s).eventually (gt_mem_nhds pos),
    eventually_gt_atTop (0:ℕ)] with a small ha
  have e : H p.μ (xi s a) < ε * a := (div_lt_iff₀ (Nat.cast_pos.mpr ha)).mp small
  exact ⟨ha,((unit_limit c s a).eventually (gt_mem_nhds e)).mono fun _ h => le_of_lt h⟩

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem entries (D : Finset (Word A a)) (ha : 0 < a) (t : ℕ) :
    ((t * (D.card+1) : ℕ):ℝ) ≤ ((D.card:ℝ)+1) * ((t*a:ℕ):ℝ) := by
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_right t ha)) (by positivity)

theorem root_small (c : FiniteCost p.μ (letter A))
    (m : Measurable w) (l : (Set.range w).Finite)
    (pos : 0 < P) (h : (ENNReal.ofReal P • μ).map w ≤ source p (t*a))
    (cheap : unit_cost p s D ≤ ε * a) :
    P * entropy μ univ (labels m l (summary s D)) (blank Ω) ≤ ε * ((t*a:ℕ):ℝ) := by
  apply (root_price c m l pos h s D).trans
  rw [Nat.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg _)

end CutOverlaps.History.Junction.Ledger
end

/-! The exact natural label and its entropy on an arbitrary
retained sample. The ordinary mesh in E is based at zero. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

open Report Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : Ω → Word A n} {P ε : ℝ}

def natural (S : Similarities A E) (W : Submodule ℝ E) (v : Word A n) :=
  (S.scalar (List.ofFn v), Junction.Mesh.key 0 (S.offset W (List.ofFn v)))

theorem natural_report (S : Similarities A E) (W : Submodule ℝ E) (n : ℕ) :
    (Scheme.raw A n).post (natural S W) = S.label W n := by
  apply report_ext
  intro x
  exact congrArg (fun w => (S.scalar w, Junction.Mesh.key 0 (S.offset W w)))
    (Scheme.letters n x)

omit [BorelSpace E] [Countable A] [MeasurableSingletonClass A] in
theorem natural_iff {v z : Word A n} :
    natural S W v = natural S W z ↔
      Trip.factor S.ρ (List.ofFn v) = Trip.factor S.ρ (List.ofFn z) ∧
      Junction.Mesh.key 0 (S.offset W (List.ofFn v)) =
        Junction.Mesh.key 0 (S.offset W (List.ofFn z)) := by
  exact (Prod.mk.injEq _ _ _ _).to_iff.trans
    (and_congr_left' (S.scalar_iff (List.ofFn v) (List.ofFn z)))

theorem natural_price (c : FiniteCost p.μ (letter A))
    (m : Measurable w) (l : (Set.range w).Finite) (pos : 0 < P)
    (h : (ENNReal.ofReal P • μ).map w ≤ source p n)
    (S : Similarities A E) (W : Submodule ℝ E) :
    P * entropy μ univ (labels m l (natural S W)) (blank Ω) ≤
      H p.μ (S.label W n) := by
  rw [←natural_report]
  apply retained m l pos h
  rw [natural_report]
  exact Similarities.label_finite (WordInfo.finite c n) W

omit [Countable A] [MeasurableSingletonClass A] in
theorem probability_le (m : Measurable w) (h : (ENNReal.ofReal P • μ).map w ≤ source p n) :
    P ≤ 1 := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  rw [Measure.map_smul] at h
  exact mass_le h

theorem color_price (μ : Measure Ω) [IsProbabilityMeasure μ] (m : Measurable w)
    (l : (Set.range w).Finite) (color : Word A n → Fin L) :
    entropy μ univ (labels m l color) (blank Ω) ≤ Real.log L / Real.log 2 := by
  obtain ⟨x,_⟩ := (show ∀ᵐ _ : Ω ∂μ, True from Eventually.of_forall fun _ => trivial).exists
  haveI : Nonempty (Fin L) := ⟨color (w x)⟩
  rw [labels,cells_eq]
  simpa only [Fintype.card_fin] using (Report.uniform μ ((readout color).pull m)).2

end CutOverlaps.History.Junction.Ledger
end
