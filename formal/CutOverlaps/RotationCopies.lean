import CutOverlaps.BookCounts
import CutOverlaps.CellsKnown
import CutOverlaps.CutFactor
import CutOverlaps.SplitBuild

/-! Draw a genuine word in a positive event by enumerating the
positive intersections with the word partition.  The ambient space
need not be finite. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Copies


variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Cells Ω) (C : Set Ω)

def support := W.parts.filter fun U => 0 < μ.real (C ∩ U)

abbrev Index := Fin (support μ W C).card

def blockOf (i : Index μ W C) := ((support μ W C).equivFin.symm i).val

omit [IsFiniteMeasure μ] in
theorem block_mem (i : Index μ W C) :
    blockOf μ W C i ∈ W.parts ∧ 0 < μ.real (C ∩ blockOf μ W C i) :=
  Finset.mem_filter.mp ((support μ W C).equivFin.symm i).property

omit [IsFiniteMeasure μ] in
theorem inhabited_block (i : Index μ W C) : (C ∩ blockOf μ W C i).Nonempty := by
  by_contra h
  have t := (block_mem μ W C i).2
  rw [Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty] at t
  exact lt_irrefl _ t

def rep (i : Index μ W C) := (inhabited_block μ W C i).choose

def weight (i : Index μ W C) := μ.real (C ∩ blockOf μ W C i)

theorem integrate (m : MeasurableSet C) {f : Ω → ℝ} (h : W.Known f) :
    (∫ z in C, f z ∂μ) = ∑ i, weight μ W C i * f (rep μ W C i) := by
  rw [W.integral_sum μ m (h.integrable μ)]
  refine Eq.trans (b := ∑ U ∈ support μ W C, ∫ z in C ∩ U, f z ∂μ) ?_ ?_
  · refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro U hu out
    have null : μ.real (C ∩ U) = 0 :=
      le_antisymm (le_of_not_gt (fun pos => out (Finset.mem_filter.mpr ⟨hu,pos⟩)))
        measureReal_nonneg
    exact setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp null)
  symm
  refine Finset.sum_bij (fun i _ => blockOf μ W C i)
    (fun i _ => ((support μ W C).equivFin.symm i).property) ?_ ?_ ?_
  · exact fun _ _ _ _ eq => (support μ W C).equivFin.symm.injective (Subtype.ext eq)
  · exact fun U hu => ⟨(support μ W C).equivFin ⟨U,hu⟩,Finset.mem_univ _,by simp [blockOf]⟩
  intro i _
  have eq : W.atPoint (rep μ W C i) = blockOf μ W C i :=
    W.eq_of_mem (block_mem μ W C i).1 (inhabited_block μ W C i).choose_spec.2
  have e : EqOn f (fun _ => f (rep μ W C i)) (C ∩ blockOf μ W C i) :=
    fun z hz => h _ _ (by rw [eq]; exact hz.2)
  rw [setIntegral_congr_fun (m.inter (W.part_meas (block_mem μ W C i).1)) e,
    setIntegral_const,smul_eq_mul]
  rfl

def share (i : Index μ W C) := weight μ W C i / μ.real C

omit [IsFiniteMeasure μ] in
theorem pos (live : 0 < μ.real C) (i : Index μ W C) : 0 < share μ W C i :=
  div_pos (block_mem μ W C i).2 live

theorem unit (m : MeasurableSet C) (live : 0 < μ.real C) :
    ∑ i, share μ W C i = 1 := by
  have e := integrate μ W C m (Known.const W 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at e
  unfold share
  rw [←Finset.sum_div,←e,div_self live.ne']

def draw (m : MeasurableSet C) (live : 0 < μ.real C) : Law Ω :=
  Law.build (share μ W C) (pos μ W C live) (unit μ W C m live) (rep μ W C)

theorem supported (m : MeasurableSet C) (live : 0 < μ.real C)
    (i : Fin (draw μ W C m live).size) : (draw μ W C m live).value i ∈ C :=
  (inhabited_block μ W C i).choose_spec.1

theorem expected (m : MeasurableSet C) (live : 0 < μ.real C)
    {f : Ω → ℝ} (h : W.Known f) :
    (∫ i, f ((draw μ W C m live).value i) ∂(draw μ W C m live).mass) =
      (∫ z in C, f z ∂μ) / μ.real C := by
  rw [Law.integrate,integrate μ W C m h,Finset.sum_div]
  unfold draw
  change ∑ i : Index μ W C, _ = _
  exact Finset.sum_congr rfl fun i _ => by
    rw [Law.build_weight]
    exact div_mul_eq_mul_div _ _ _


end Copies
end CutOverlaps.Dictionary.MetricCode
end

/-! The history of k independent draws records a separate cell
for each draw. Every history event is a rectangle. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Copies


variable {Ω : Type*} [MeasurableSpace Ω] (p : Law Ω) (k : ℕ)
    {P Q R : Cells Ω}

abbrev Paths := Samples (fun _ : Fin k => p)
abbrev joint := Narrow.copies (fun _ : Fin k => p)

def path (x : Paths p k) (i : Fin k) := p.value (x i)

def history (P : Cells Ω) :=
  label (fun x : Paths p k => fun i => P.atPoint (path p k x i))

theorem mem (P : Cells Ω) (x y : Paths p k) :
    y ∈ (history p k P).atPoint x ↔ ∀ i, path p k y i ∈ P.atPoint (path p k x i) := by
  change (fun i => P.atPoint (path p k y i)) = (fun i => P.atPoint (path p k x i)) ↔ _
  constructor
  · intro h i
    rw [←show P.atPoint (path p k y i) = P.atPoint (path p k x i) from congrFun h i]
    exact P.mem _
  exact fun h => funext fun i => P.stable (h i)

theorem refines (r : Q.refines P) : (history p k Q).refines (history p k P) :=
  fun x y h => (mem p k P x y).mpr fun i => r _ ((mem p k Q x y).mp h i)

theorem rectangle {C : Set (Paths p k)} (h : C ∈ (history p k P).parts) :
    Narrow.rectangle (fun _ : Fin k => p) C := by
  obtain ⟨z,rfl⟩ := (history p k P).represented h
  intro i x hx y hy
  rw [mem] at hx hy ⊢
  intro j
  by_cases e : j = i
  · subst j
    simpa only [path,Narrow.replace,Function.update_self] using hy i
  simpa only [path,Narrow.replace,Function.update_of_ne e] using hx j

def mass (P : Cells Ω) (i : Fin p.size) :=
  p.mass.real {j | p.value j ∈ P.atPoint (p.value i)}

theorem mass_pos (P : Cells Ω) (i : Fin p.size) : 0 < mass p P i :=
  (p.positive i).trans_le (measureReal_mono (singleton_subset_iff.mpr (P.mem _)))

theorem product_mass (P : Cells Ω) (x : Paths p k) :
    (joint p k).real ((history p k P).atPoint x) = ∏ i, mass p P (x i) := by
  have eq : (history p k P).atPoint x =
      Set.pi univ (fun i => {j | p.value j ∈ P.atPoint (p.value (x i))}) := by
    ext y
    rw [mem]
    exact ⟨fun h i _ => h i,fun h i => h i (mem_univ _)⟩
  rw [eq,joint,Narrow.copies,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

omit [MeasurableSpace Ω] in
theorem marginal (i : Fin k) (f : Ω → ℝ) :
    (∫ x, f (path p k x i) ∂joint p k) = ∫ j, f (p.value j) ∂p.mass := by
  have eval : MeasurePreserving (fun x : Paths p k => x i) (joint p k) p.mass :=
    measurePreserving_eval (fun _ : Fin k => p.mass) i
  have e := integral_map eval.measurable.aemeasurable
    (Integrable.of_finite (f := fun j => f (p.value j)) (μ := (joint p k).map (fun x => x i))).aestronglyMeasurable
  rw [eval.map_eq] at e
  exact e.symm


end Copies
end CutOverlaps.Dictionary.MetricCode
end

/-! A history compatible with the root has the ordinary conditional
mass ratio on every sampled word, including repeated readings. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Copies


variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Cells Ω) (C : Set Ω)
    (m : MeasurableSet C) (live : 0 < μ.real C)
    {P Q R : Cells Ω}
local notation "d" => draw μ W C m live

theorem conditional (known : W.refines P)
    (i : Fin (d).size) :
    mass d P i = μ.real (C ∩ P.atPoint ((d).value i)) / μ.real C := by
  let D := P.atPoint ((d).value i)
  let f := D.indicator (fun _ => (1 : ℝ))
  have md : MeasurableSet D := P.meas _
  have h : W.Known f := by
    intro z y hy
    have iff : y ∈ D ↔ z ∈ D := by
      constructor
      · intro a
        have eq := (P.stable (known z hy)).symm.trans (P.stable a)
        exact eq.subset (P.mem z)
      intro a
      exact (P.stable a).subset (known z hy)
    simp only [f,Set.indicator,iff]
  have eq : (fun j => f ((d).value j)) = {j | (d).value j ∈ D}.indicator (fun _ => (1 : ℝ)) := by
    ext j
    simp [f,Set.indicator]
  have a := expected μ W C m live h
  rw [eq,integral_indicator (Set.toFinite _).measurableSet,setIntegral_const,smul_eq_mul,
    mul_one] at a
  change _ = (∫ z in C, D.indicator (fun _ => (1:ℝ)) z ∂μ) / _ at a
  rw [integral_indicator md,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    measureReal_def,Measure.restrict_apply md,inter_comm] at a
  exact a

theorem bits_atom (known : W.refines P) (start : P.refines R) (root : C ∈ R.parts)
    (i : Fin (d).size) :
    bits (mass d P i) = pointCost μ univ P ((d).value i) - bits (μ.real C) := by
  have eq := R.eq_of_mem root (supported μ W C m live i)
  have sub : P.atPoint ((d).value i) ⊆ C := (start _).trans eq.subset
  have e := conditional μ W C m live known i
  rw [inter_eq_right.mpr sub] at e
  have h := mass_pos d P i
  rw [e] at h
  have pos := (div_pos_iff_of_pos_right live).mp h
  rw [e,pointCost,univ_inter,bits,bits,bits,Real.log_div pos.ne' live.ne']
  ring


end Copies
end CutOverlaps.Dictionary.MetricCode
end

/-! The surprisal of the entire history is the sum of the
one-word surprisals. The root probability cancels between levels. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Copies


variable {Ω : Type*} [MeasurableSpace Ω] (p : Law Ω) (k : ℕ)
    {P Q R : Cells Ω}

theorem tuple_bits (P : Cells Ω) (x : Paths p k) :
    pointCost (joint p k) univ (history p k P) x = ∑ i, bits (mass p P (x i)) := by
  rw [pointCost,univ_inter,product_mass]
  unfold bits
  rw [Real.log_prod (fun i _ => (mass_pos p P (x i)).ne'),
    ←Finset.sum_neg_distrib,Finset.sum_div]

section
variable (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Cells Ω) (C : Set Ω)
    (m : MeasurableSet C) (live : 0 < μ.real C)
local notation "d" => draw μ W C m live

theorem unpack (known : W.refines Q) (step : Q.refines P)
    (start : P.refines R) (root : C ∈ R.parts) (x : Paths d k) :
    score (joint d k) univ (history d k Q) (history d k P) x =
      ∑ i, score μ univ Q P (path d k x i) := by
  rw [score,Cells.pair_comm,absorbed (refines d k step),tuple_bits,tuple_bits,
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bits_atom μ W C m live known (step.trans start) root,
    bits_atom μ W C m live (known.trans step) start root,
    score,Cells.pair_comm,absorbed step,path]
  ring

theorem account (known : W.refines Q) (step : Q.refines P)
    (start : P.refines R) (root : C ∈ R.parts) :
    μ.real C * entropy (joint d k) univ (history d k Q) (history d k P) =
      k * (∫ z in C, score μ univ Q P z ∂μ) := by
  rw [entropy,setIntegral_univ]
  simp_rw [unpack k μ W C m live known step start root]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),Finset.mul_sum]
  have eq (i : Fin k) :
      μ.real C * (∫ x, score μ univ Q P (path d k x i) ∂joint d k) =
        ∫ z in C, score μ univ Q P z ∂μ := by
    have h := (Known.score μ Q P).mono ((known.trans step).pair known)
    rw [marginal,expected μ W C m live h,mul_div_cancel₀ _ live.ne']
  simp_rw [eq]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end

end Copies
end CutOverlaps.Dictionary.MetricCode
end

/-! Disintegrating over the initial labels. Zero mass labels are
absent from the sum and no normalization assumption is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Copies


variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W R : Cells Ω) (k : ℕ)
    {P Q : Cells Ω}

abbrev Root := Index μ R univ
abbrev base (i : Root μ R) := blockOf μ R univ i

omit [IsFiniteMeasure μ] in
theorem member (i : Root μ R) : base μ R i ∈ R.parts := (block_mem μ R univ i).1

omit [IsFiniteMeasure μ] in
theorem live_root (i : Root μ R) : 0 < μ.real (base μ R i) := by
  simpa only [univ_inter] using (block_mem μ R univ i).2

def law (i : Root μ R) := draw μ W (base μ R i)
  (R.part_meas (member μ R i)) (live_root μ R i)

theorem in_root (i : Root μ R) (a : Fin (law μ W R i).size) :
    (law μ W R i).value a ∈ base μ R i :=
  supported μ W _ _ _ a

theorem sum_roots {f : Ω → ℝ} (ok : Integrable f μ) :
    ∑ i : Root μ R, (∫ z in base μ R i, f z ∂μ) = ∫ z, f z ∂μ := by
  rw [←setIntegral_univ (μ := μ) (f := f),R.integral_sum μ MeasurableSet.univ ok]
  refine Eq.trans (b := ∑ U ∈ support μ R univ, ∫ z in univ ∩ U, f z ∂μ) ?_ ?_
  · refine Finset.sum_bij (fun i _ => base μ R i)
      (fun i _ => ((support μ R univ).equivFin.symm i).property) ?_ ?_ ?_
    · exact fun _ _ _ _ eq => (support μ R univ).equivFin.symm.injective (Subtype.ext eq)
    · exact fun U hu =>
        ⟨(support μ R univ).equivFin ⟨U,hu⟩,Finset.mem_univ _,by simp [base,blockOf]⟩
    exact fun i _ => by rw [univ_inter]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro U hu out
  have null : μ.real (univ ∩ U) = 0 :=
    le_antisymm (le_of_not_gt (fun pos => out (Finset.mem_filter.mpr ⟨hu,pos⟩)))
      measureReal_nonneg
  exact setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp null)

theorem total :
    ∑ i : Root μ R, μ.real (base μ R i) = μ.real univ := by
  simpa only [setIntegral_const,integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
    (sum_roots μ R (integrable_const (1:ℝ)))

theorem sum_cost (known : W.refines Q) (step : Q.refines P) (start : P.refines R) :
    (∑ i : Root μ R, μ.real (base μ R i) *
      entropy (joint (law μ W R i) k) univ (history (law μ W R i) k Q)
        (history (law μ W R i) k P)) = k * entropy μ univ Q P := by
  conv_rhs => rw [entropy,setIntegral_univ,←sum_roots μ R (score_integrable μ univ Q P),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    account k μ W (base μ R i) _ _ known step start (member μ R i)

theorem sum_mean {f : Ω → ℝ} (h : W.Known f) :
    (∑ i : Root μ R, μ.real (base μ R i) *
      (∫ j, f ((law μ W R i).value j) ∂(law μ W R i).mass)) = ∫ z, f z ∂μ := by
  rw [←sum_roots μ R (h.integrable μ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold law
  rw [expected μ W _ _ _ h,mul_div_cancel₀ _ (live_root μ R i).ne']


end Copies
end CutOverlaps.Dictionary.MetricCode
end

/-! The entropy of the fixed translation sum is a single budget.
At a fixed refinement, subtract the reduction in this potential
before paying for the remaining information in the answers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Copies


variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W R : Cells Ω) (k : ℕ)
    {P Q : Cells Ω} (X : J → Ω → ℝ)

def summed (p : Law Ω) (k : ℕ) (X : J → Ω → ℝ) (x : Paths p k) :=
  fun j => ∑ i, X j (path p k x i)

def side (p : Law Ω) (k : ℕ) (X : J → Ω → ℝ) := label (summed p k X)

def potential (P : Cells Ω) :=
  ∑ i : Root μ R, μ.real (base μ R i) *
    entropy (joint (law μ W R i) k) univ (side (law μ W R i) k X) (history (law μ W R i) k P)

def givenSum (P Q : Cells Ω) :=
  ∑ i : Root μ R, μ.real (base μ R i) *
    entropy (joint (law μ W R i) k) univ (history (law μ W R i) k Q)
      ((history (law μ W R i) k P).pair (side (law μ W R i) k X))

theorem potential_nn (P : Cells Ω) : 0 ≤ potential μ W R k X P :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (live_root μ R i).le (entropy_nonneg _ MeasurableSet.univ _ _)

theorem potential_mono (step : Q.refines P) :
    potential μ W R k X Q ≤ potential μ W R k X P :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (entropy_mono _ MeasurableSet.univ _ (refines _ k step)) (live_root μ R i).le

theorem potential_step (known : W.refines Q) (step : Q.refines P) (start : P.refines R) :
    k * entropy μ univ Q P + potential μ W R k X Q =
      potential μ W R k X P + givenSum μ W R k X P Q := by
  rw [←sum_cost μ W R k known step start,potential,potential,givenSum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←mul_add,←mul_add]
  have eq := balance (joint (law μ W R i) k) univ (history (law μ W R i) k Q)
    (history (law μ W R i) k P) (side (law μ W R i) k X)
  rw [Cells.pair_comm (history (law μ W R i) k P) _,absorbed (refines _ k step)] at eq
  exact congrArg (μ.real (base μ R i) * ·) eq


end Copies
end CutOverlaps.Dictionary.MetricCode
end

/-! Encode a whole collection of fixed translation sums by integer
multiplicities in a single list attached to the root cell. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Copies


variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W R : Cells Ω) (k : ℕ)
    {P Q : Cells Ω} (X : J → Ω → ℝ)

def coded (R : Cells Ω) (X : J → Ω → ℝ) (I : Type*) :=
  ∀ C ∈ R.parts, ∃ v : I → J → ℝ, ∀ x ∈ C,
    ∃ s : Finset I, (fun j => X j x) = ∑ i ∈ s, v i

variable {I : Type*} [Fintype I]

theorem root_price (h : coded R X I) (a : Root μ R) (P : Cells Ω) :
    entropy (joint (law μ W R a) k) univ (side (law μ W R a) k X)
      (history (law μ W R a) k P) ≤
      (Fintype.card I:ℝ) * (Real.log (k+1) / Real.log 2) := by
  obtain ⟨v,fit⟩ := h _ (member μ R a)
  have loose : (history (law μ W R a) k P).refines (blank _) := by
    intro z y _
    rw [blank_at]
    exact mem_univ _
  refine (entropy_mono _ MeasurableSet.univ _ loose).trans ?_
  refine choices (f := summed (law μ W R a) k X) _ (Dictionary.read v) ?_
  intro x
  choose s hs using fun i => fit _ (in_root μ W R a (x i))
  refine ⟨counts s,?_⟩
  rw [←reconstruct]
  simp_rw [←hs]
  funext j
  rw [Finset.sum_apply]
  rfl

theorem potential_le (h : coded R X I) (P : Cells Ω) :
    potential μ W R k X P ≤
      μ.real univ * ((Fintype.card I:ℝ) * (Real.log (k+1) / Real.log 2)) := by
  rw [←total μ R,Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (root_price μ W R k X h a P) (live_root μ R a).le


end Copies
end CutOverlaps.Dictionary.MetricCode
end
