import CutOverlaps.RotationJoining

/-! Two-sided comparison for all bounded tests of the words
around one cut, uniformly in both lengths. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

theorem bounded {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ctl : MobiusOverlaps.Cuts.Controls P Q D η)
    (pd : 0 ≤ D) (pe : 0 ≤ η) {f : Ω → ℝ} (me : Measurable f)
    (nn : ∀ x, 0 ≤ f x) (cap : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂Q) ≤ D * (∫ x, f x ∂P) + η := by
  have it (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound me.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]
      exact cap x)
  have pos := mul_nonneg pd (show 0 ≤ ∫ x, f x ∂P from integral_nonneg nn)
  rw [←ENNReal.ofReal_le_ofReal_iff (add_nonneg pos pe),ENNReal.ofReal_add pos pe,
    ENNReal.ofReal_mul pd,ofReal_integral_eq_lintegral_ofReal (it Q) (Eventually.of_forall nn),
    ofReal_integral_eq_lintegral_ofReal (it P) (Eventually.of_forall nn)]
  exact ctl _ me.ennreal_ofReal (fun x => (ENNReal.ofReal_le_ofReal (cap x)).trans_eq
    ENNReal.ofReal_one)

theorem finite {P Q : Measure (Path A)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (ctl : MobiusOverlaps.Cuts.Controls P Q D η) (pd : 0 ≤ D) (pe : 0 ≤ η)
    {f : Word A m → Word A n → ℝ} (test : ∀ u v, f u v ∈ Icc (0:ℝ) 1) :
    (∑ u, ∑ v, Q.real (LocalRatio.window u v) * f u v) ≤
      D * (∑ u, ∑ v, P.real (LocalRatio.window u v) * f u v) + η := by
  rw [←both P f,←both Q f]
  have ma : Measurable (past (A := A) m) := (measurable_block _ _).comp (measurable_shift _)
  exact bounded ctl pd pe ((measurable_of_finite (Function.uncurry f)).comp
    (ma.prodMk (measurable_block 0 n))) (fun _ => (test _ _).1) (fun _ => (test _ _).2)

theorem direct (pe : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {m n} (f : Word A m → Word A n → ℝ),
      (∀ u v, f u v ∈ Icc (0:ℝ) 1) →
        (∑ u, ∑ v, mass p (Fin.append u v) * f u v) ≤
          D * (∑ u, ∑ v, mass p u * mass p v * f u v) + η := by
  obtain ⟨D,big,ctl⟩ := truncate p.reverse_cut pe
  refine ⟨D,big,fun _ test => ?_⟩
  simpa only [real_window p,joint_window p] using finite ctl (zero_le_one.trans big) pe.le test

theorem inverse (pe : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {m n} (f : Word A m → Word A n → ℝ),
      (∀ u v, f u v ∈ Icc (0:ℝ) 1) →
        (∑ u, ∑ v, mass p u * mass p v * f u v) ≤
          D * (∑ u, ∑ v, mass p (Fin.append u v) * f u v) + η := by
  obtain ⟨D,big,ctl⟩ := truncate p.cut pe
  refine ⟨D,big,fun _ test => ?_⟩
  simpa only [real_window p,joint_window p] using finite ctl (zero_le_one.trans big) pe.le test

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! Comparison of finite expectations. Both lengths vary, and
tests may depend arbitrarily on all three observed strings. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [Fintype A] {n r : ℕ}

abbrev Scheme (A : Type*) := (r n : ℕ) → Edge A r → Word A n → ℝ

def price (P : Scheme A) (f : Edge A r → Word A n → ℝ) :=
  ∑ e, ∑ v, P r n e v * f e v

def good (f : Edge A r → Word A n → ℝ) := ∀ e v, f e v ∈ Icc (0:ℝ) 1

def compare (P Q : Scheme A) :=
  ∀ η : ℝ, 0 < η → ∃ D : ℝ, 1 ≤ D ∧ ∀ {r n} (f : Edge A r → Word A n → ℝ),
    good f → price P f ≤ D * price Q f + η

theorem compare.trans {P Q R : Scheme A} (h : compare P Q) (g : compare Q R) :
    compare P R := by
  intro η pos
  obtain ⟨D,d,one⟩ := h _ (half_pos pos)
  have pd := zero_lt_one.trans_le d
  obtain ⟨B,b,two⟩ := g _ (div_pos (half_pos pos) pd)
  refine ⟨D*B,one_le_mul_of_one_le_of_one_le d b,fun f hf => ?_⟩
  refine (one f hf).trans ((add_le_add_left (mul_le_mul_of_nonneg_left
    (two f hf) pd.le) _).trans_eq ?_)
  rw [mul_add,mul_div_cancel₀ _ pd.ne',add_assoc,add_halves,mul_assoc]

variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

def original (p : Process A) : Scheme A := fun r n e v => mass p (put A n r (e,v))

def lastFree (p : Process A) : Scheme A :=
  fun _ _ e v => mass p (Fin.append e.1 v) * mass p e.2

def free (p : Process A) : Scheme A :=
  fun _ _ e v => mass p e.1 * mass p v * mass p e.2

def replaced (p : Process A) : Scheme A :=
  fun _ n e v => row p n e * mass p v

theorem test_mean {f : Word A n → ℝ} (h : ∀ v, f v ∈ Icc (0:ℝ) 1) :
    (∑ v, mass p v * f v) ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun v _ => mul_nonneg (mass_nn p _) (h v).1),?_⟩
  exact (Finset.sum_le_sum fun v _ =>
    mul_le_of_le_one_right (mass_nn p v) (h v).2).trans_eq (total p n)

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! Remove or restore the right-hand cut. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

def atLast (f : Edge A r → Word A n → ℝ) (u : Word A (r+n)) (v : Word A r) :=
  let z := (LocalRatio.join A r n).symm u
  f (z.1,v) z.2

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem last_sum (f : Edge A r → Word A n → ℝ) (g : Word A (r+n) → Word A r → ℝ) :
    ∑ u, ∑ v, g u v * atLast f u v =
      ∑ e : Edge A r, ∑ w, g (Fin.append e.1 w) e.2 * f e w := by
  rw [←Equiv.sum_comp (LocalRatio.join A r n),Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  simp only [atLast,Equiv.symm_apply_apply]
  rfl

theorem last_direct : compare (original p) (lastFree p) := by
  intro η pe
  obtain ⟨D,big,ctl⟩ := direct p pe
  refine ⟨D,big,fun f test => ?_⟩
  have h := ctl (atLast f) (fun _ _ => test _ _)
  rw [last_sum f (fun u v => mass p (Fin.append u v)),
    last_sum f (fun u v => mass p u * mass p v)] at h
  exact h

theorem last_inverse : compare (lastFree p) (original p) := by
  intro η pe
  obtain ⟨D,big,ctl⟩ := inverse p pe
  refine ⟨D,big,fun f test => ?_⟩
  have h := ctl (atLast f) (fun _ _ => test _ _)
  rw [last_sum f (fun u v => mass p (Fin.append u v)),
    last_sum f (fun u v => mass p u * mass p v)] at h
  exact h

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! The remaining comparison integrates out an independent right
string before testing the cut on the left. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

def atFirst (f : Edge A r → Word A n → ℝ) (u : Word A r) (v : Word A n) :=
  ∑ z : Word A r, mass p z * f (u,z) v

omit [MeasurableSingletonClass A] in
theorem first_sum (f : Edge A r → Word A n → ℝ) (g : Word A r → Word A n → ℝ) :
    ∑ u, ∑ v, g u v * atFirst p f u v =
      ∑ e : Edge A r, ∑ v, g e.1 v * mass p e.2 * f e v := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  simp only [atFirst,Finset.mul_sum,mul_assoc]

theorem first_direct : compare (lastFree p) (free p) := by
  intro η pe
  obtain ⟨D,big,ctl⟩ := direct p pe
  refine ⟨D,big,fun f test => ?_⟩
  have h := ctl (atFirst p f) (fun u v => test_mean p (fun z => test (u,z) v))
  rw [first_sum p f (fun u v => mass p (Fin.append u v)),
    first_sum p f (fun u v => mass p u * mass p v)] at h
  exact h

theorem first_inverse : compare (free p) (lastFree p) := by
  intro η pe
  obtain ⟨D,big,ctl⟩ := inverse p pe
  refine ⟨D,big,fun f test => ?_⟩
  have h := ctl (atFirst p f) (fun u v => test_mean p (fun z => test (u,z) v))
  rw [first_sum p f (fun u v => mass p (Fin.append u v)),
    first_sum p f (fun u v => mass p u * mass p v)] at h
  exact h

theorem forward : compare (original p) (free p) :=
  (last_direct p).trans (first_direct p)

theorem backward : compare (free p) (original p) :=
  (first_inverse p).trans (last_inverse p)

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! Independently redraw only the middle. True versus independent
comparison follows in both directions by projecting the two-cut
comparison to the outer strings and keeping the new draw independent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

def reset (f : Edge A r → Word A n → ℝ) (e : Edge A r) (_ : Word A n) :=
  ∑ v, mass p v * f e v

theorem reset_good {f : Edge A r → Word A n → ℝ} (h : good f) :
    good (reset p f) := fun e _ => test_mean p (h e)

omit [MeasurableSingletonClass A] in
theorem reset_original (f : Edge A r → Word A n → ℝ) :
    price (original p) (reset p f) = price (replaced p) f := by
  unfold price original reset replaced
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [←Finset.sum_mul]
  simp only [Bind.row,Finset.mul_sum,mul_assoc]

theorem reset_free (f : Edge A r → Word A n → ℝ) :
    price (free p) (reset p f) = price (free p) f := by
  unfold price free reset
  refine Finset.sum_congr rfl fun e _ => ?_
  have re (v : Word A n) : mass p e.1 * mass p v * mass p e.2 =
      mass p e.1 * mass p e.2 * mass p v := mul_right_comm _ _ _
  simp only [re]
  rw [←Finset.sum_mul,←Finset.mul_sum,total p n,mul_one]
  simp only [Finset.mul_sum,mul_assoc]

theorem redraw : compare (original p) (replaced p) := by
  apply (forward p).trans
  intro η pe
  obtain ⟨D,big,ctl⟩ := backward p η pe
  refine ⟨D,big,fun f test => ?_⟩
  simpa only [reset_original,reset_free] using ctl (reset p f) (reset_good p test)

theorem restore : compare (replaced p) (original p) := by
  refine compare.trans ?_ (backward p)
  intro η pe
  obtain ⟨D,big,ctl⟩ := forward p η pe
  refine ⟨D,big,fun f test => ?_⟩
  simpa only [reset_original,reset_free] using ctl (reset p f) (reset_good p test)

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! A single fixed domination constant controls the loss from
accepting an independent middle string, uniformly in the two lengths. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

def loss (D : ℝ) (n : ℕ) (e : Edge A r) :=
  ∑ v : Word A n, max 0 (mass p v - D * inside p e v)

omit [MeasurableSingletonClass A] in
theorem loss_nn (D : ℝ) (n : ℕ) (e : Edge A r) : 0 ≤ loss p D n e :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

def expensive (D : ℝ) (e : Edge A r) (v : Word A n) :=
  if D * inside p e v ≤ mass p v then (1:ℝ) else 0

omit [MeasurableSingletonClass A] in
theorem test_expensive (D : ℝ) (e : Edge A r) (v : Word A n) :
    expensive p D e v ∈ Icc (0:ℝ) 1 := by
  unfold expensive
  split <;> simp

variable [Nonempty A]

theorem defect (hp : p.Positive) (D : ℝ) (n r : ℕ) :
    (∑ e : Edge A r, Bind.row p n e * loss p D n e) =
      price (replaced p) (expensive (r := r) (n := n) p D) -
        D * price (original p) (expensive (r := r) (n := n) p D) := by
  unfold price
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [loss,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold replaced original expensive
  split
  next le =>
    rw [max_eq_right (sub_nonneg.mpr le),mul_one,mul_one,mul_sub,
      mul_left_comm (Bind.row p n e) D,row_inside p hp]
  next no =>
    rw [max_eq_left (sub_nonpos.mpr (lt_of_not_ge no).le)]
    ring

theorem uniform (hp : p.Positive) (pe : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r n : ℕ, (∑ e : Edge A r, Bind.row p n e * loss p D n e) ≤ η := by
  obtain ⟨D,big,cap⟩ := restore p η pe
  refine ⟨D,big,fun r n => ?_⟩
  rw [defect p hp]
  exact sub_le_iff_le_add'.mpr (cap _ (test_expensive p D))

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! A positive proportion of boundary pairs works simultaneously
for every prospective inner subdistribution of the word law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

def view (n r : ℕ) (x : Path A) :=
  edge (enough n r) (block 0 (pad n r) x)

def eligible (D η : ℝ) (n r : ℕ) :=
  {x | loss p D n (view n r x) ≤ η}

theorem fixed (D η : ℝ) (n r : ℕ) :
    Forecast.fixed (words A (pad n r)) (eligible p D η n r) := by
  intro x hx y hy
  change block 0 (pad n r) y = block 0 (pad n r) x at hy
  simpa only [eligible,mem_setOf_eq,view,hy] using hx

theorem mean (n r : ℕ) (f : Edge A r → ℝ) :
    (∫ x, f (view n r x) ∂p.law) = ∑ e, Bind.row p n e * f e := by
  unfold view
  rw [now p (fun v => f (edge (enough n r) v)),
    ← Equiv.sum_comp (put A n r),Fintype.sum_prod_type]
  simp only [edge_put,Bind.row,Finset.sum_mul]

theorem abundant (pe : 0 < η)
    (low : (∑ e : Edge A r, Bind.row p n e * loss p D n e) ≤ η/2) :
    1/2 ≤ p.law.real (eligible p D η n r) := by
  let B := eligible p D η n r
  have mb : MeasurableSet B := (fixed p _ _ _ _).meas
  have read : (words A (pad n r)).Known (fun x => loss p D n (view n r x)) := by
    intro x y hy
    change block 0 (pad n r) y = block 0 (pad n r) x at hy
    simp only [view,hy]
  have le : ∀ x, η * Ballot.mark Bᶜ x ≤ loss p D n (view n r x) := by
    intro x
    by_cases h : x ∈ Bᶜ
    · rw [Ballot.mark_value h,mul_one]
      exact (lt_of_not_ge (show ¬ loss p D n (view n r x) ≤ η from h)).le
    rw [Ballot.mark,indicator_of_notMem h,mul_zero]
    exact loss_nn p _ _ _
  have price := integral_mono ((Ballot.mark_int p.law mb.compl).const_mul η)
    (read.integrable p.law) le
  rw [integral_const_mul,Ballot.mark_mean p.law mb.compl,probReal_compl_eq_one_sub mb,
    mean p n r (loss p D n)] at price
  change 1/2 ≤ p.law.real B
  apply le_of_mul_le_mul_left _ pe
  linarith only [price,low]

def plentiful (D η : ℝ) :=
  ∀ n r, 1/2 ≤ p.law.real (eligible p D η n r)

variable [Nonempty A]

theorem exists_plentiful (hp : p.Positive) (pe : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ plentiful p D η := by
  obtain ⟨D,big,low⟩ := uniform p hp (half_pos pe)
  exact ⟨D,big,fun n r => abundant p pe (low r n)⟩

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! A test on the entire list of boundaries costs at most the
unhalved variation of the conditional product approximation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

theorem transfer (hp : p.Positive) (n : ℕ) (g : (Fin (k+1) → Edge A r) → ℝ)
    (test : ∀ E, g E ∈ Icc (0:ℝ) 1) :
    ∑ E, Bind.outside p n E * g E ≤
      (∫ x, g (edge (enough n r) ∘ runs (pad n r) (k+1) x) ∂p.law) +
        variation p n r k := by
  rw [expected p (fun v => g (edge (enough n r) ∘ v)),
    ← Equiv.sum_comp (frames A (k+1) n r),Fintype.sum_prod_type]
  unfold variation
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun E _ => ?_
  have norm : ∑ w : Run A n (k+1), ∏ i, inside p (E i) (w i) = 1 := by
    rw [←Fintype.prod_sum (fun i v => inside p (E i) (v : Word A n))]
    simp only [inside_one p hp,Finset.prod_const_one]
  rw [show Bind.outside p n E * g E =
      (∑ w : Run A n (k+1), Bind.outside p n E * ∏ i, inside p (E i) (w i)) * g E by
        rw [←Finset.mul_sum,norm,mul_one], Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [edges]
  generalize actual p (frames A (k+1) n r (E,w)) = a
  generalize Bind.outside p n E * ∏ i, inside p (E i) (w i) = b
  rw [←sub_le_iff_le_add',←sub_mul,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (test E).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (test E).2)

def available (D η : ℝ) (n : ℕ) (E : Fin k → Edge A r) :=
  Finset.univ.filter fun i => loss p D n (E i) ≤ η

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem count (D η : ℝ) (n r k : ℕ) (x : Path A) :
    (available p D η n (edge (enough n r) ∘ runs (pad n r) k x)).card =
      Refresh.count (Refresh.events (pad n r) (eligible p D η n r)) k x := by
  rw [available,Refresh.count,Finset.card_filter,Finset.card_filter,Finset.sum_range]
  rfl

end Redraw
end CutOverlaps.Dictionary.MetricCode
end

/-! The number of segments is fixed before their edge length,
and all estimates hold simultaneously for every inner length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Redraw
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}

def shortage (D η : ℝ) (m n r k : ℕ) :=
  ∑ E : Fin (k+1) → Edge A r, Bind.outside p n E *
    (if (available p D η n E).card < m then 1 else 0)

theorem shortage_le (hp : p.Positive) (many : plentiful p D η) (m n r k : ℕ) :
    shortage p D η m n r k ≤
      p.law.real (Refresh.few (Refresh.events (pad n r) (eligible p D η n r)) m (k+1)) +
        variation p n r k := by
  let S := Refresh.few (Refresh.events (pad n r) (eligible p D η n r)) m (k+1)
  have me : MeasurableSet S :=
    (Refresh.few_known p (Refresh.events_trial p (fixed p D η n r) (many n r)) m (k+1)).meas
  let g := fun E : Fin (k+1) → Edge A r =>
    if (available p D η n E).card < m then (1:ℝ) else 0
  have eq : (fun x => g (edge (enough n r) ∘ runs (pad n r) (k+1) x)) = Ballot.mark S := by
    funext x
    simp only [g,count,Ballot.mark,indicator,S,Refresh.few,mem_setOf_eq]
  have h := transfer p hp n g (fun E => by unfold g; split <;> simp)
  rw [eq,Ballot.mark_mean p.law me] at h
  exact h

theorem schedule (hp : p.Positive) (pe : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ᶠ r in atTop, ∀ n : ℕ,
        variation p n r k ≤ ε ∧ shortage p D η m n r k ≤ ε := by
  obtain ⟨D,big,many⟩ := exists_plentiful p hp pe
  refine ⟨D,big,fun m ε pos => ?_⟩
  have good := Refresh.positions p m (by norm_num : (0:ℝ) < 1/2) (half_pos pos)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually good] with k high
  filter_upwards [approximate p hp k (half_pos pos)] with r close
  intro n
  refine ⟨(close n).trans (half_le_self pos.le), (shortage_le p hp many m n r k).trans ?_⟩
  exact (add_le_add (high _ _ (fixed p D η n r) (many n r)) (close n)).trans_eq (add_halves _)

end Redraw
end CutOverlaps.Dictionary.MetricCode
end
