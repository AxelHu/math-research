import CutOverlaps.RotationConditioning

/-! Concatenation of a finite string of equal-length words.
The recursive length keeps all splittings definitionally aligned. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*} {k b r : ℕ}

abbrev Run (A : Type*) (b k : ℕ) := Fin k → Word A b

def size (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b + size b k

theorem size_eq (b k : ℕ) : size b k = b*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [size,ih,Nat.mul_succ,Nat.add_comm]

def pack (A : Type*) (b : ℕ) : (k : ℕ) → Run A b k ≃ Word A (size b k)
  | 0 => Equiv.ofUnique (Fin 0 → Word A b) (Fin 0 → A)
  | k+1 =>
    (Fin.consEquiv (fun _ => Word A b)).symm.trans
      (((Equiv.refl _).prodCongr (pack A b k)).trans (LocalRatio.join A b (size b k)))

theorem pack_succ (w : Run A b (k+1)) :
    pack A b (k+1) w = Fin.append (w 0) (pack A b k (Fin.tail w)) := rfl

theorem pack_cons (u : Word A b) (w : Run A b k) :
    pack A b (k+1) (Fin.cons u w) = Fin.append u (pack A b k w) := by
  rw [pack_succ,Fin.cons_zero,Fin.tail_cons]

theorem head_le (h : r ≤ b) (k : ℕ) : r ≤ size b (k+1) :=
  h.trans (Nat.le_add_right _ _)

theorem first (h : r ≤ b) (w : Run A b (k+1)) :
    start (head_le h k) (pack A b (k+1) w) = start h (w 0) := by
  rw [pack_succ]
  funext i
  exact Fin.append_left _ _ ⟨i.val,i.isLt.trans_le h⟩

theorem split [Fintype A] (f : Run A b (k+1) → ℝ) :
    ∑ w, f w = ∑ u : Word A b, ∑ w : Run A b k, f (Fin.cons u w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Word A b)) f,Fintype.sum_prod_type]
  rfl

end Bind
end CutOverlaps.Dictionary.MetricCode
end

/-! The approximating joint law uses a correction depending
only on the two edge strings of every segment. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

abbrev Edge (A : Type*) (r : ℕ) := Word A r × Word A r

def edge (h : r ≤ b) (u : Word A b) : Edge A r := (start h u,finish h u)

def links : (k : ℕ) → (Fin (k+1) → Edge A r) → ℝ
  | 0, _ => 1
  | k+1, w =>
    seam p (w 0).2 (Fin.tail w 0).1 * links k (Fin.tail w)

def model (h : r ≤ b) (w : Run A b (k+1)) :=
  links p k (edge h ∘ w) * ∏ i, mass p (w i)

def actual (w : Run A b k) := mass p (pack A b k w)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem init (h : r ≤ b) (w : Run A b (0+1)) :
    model p h w = actual p w := by
  have eq : pack A b 1 w = w 0 := by
    rw [pack_succ]
    exact funext fun i => Fin.append_left _ _ i
  unfold actual model
  rw [eq,links,one_mul,Fin.prod_univ_succ]
  simp
  rfl

omit [MeasurableSingletonClass A] [Fintype A] in
theorem step (h : r ≤ b) (u : Word A b) (w : Run A b (k+1)) :
    model p h (Fin.cons u w) = mass p u * seam p (finish h u) (start h (w 0)) *
      model p h w := by
  have e : edge h ∘ (Fin.cons u w) = Fin.cons (edge h u) (edge h ∘ w) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  unfold model
  rw [e,links,Fin.cons_zero,Fin.tail_cons,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply,edge]
  ring

omit [MeasurableSingletonClass A] [Fintype A] in
theorem positive (h : r ≤ b) (w : Run A b (k+1)) : 0 ≤ model p h w := by
  induction k with
  | zero => rw [init];exact mass_nn p _
  | succ k ih =>
    rw [←Fin.cons_self_tail w, step]
    exact mul_nonneg (mul_nonneg (mass_nn p _) (seam_nn p _ _)) (ih _)

end Bind
end CutOverlaps.Dictionary.MetricCode
end

/-! Exact preservation of total mass and absolute errors when
one block is added using the boundary likelihood. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

theorem actual_sum (b k : ℕ) : ∑ w : Run A b k, actual p w = 1 := by
  unfold actual
  rw [Equiv.sum_comp (pack A b k) (mass p),LocalRatio.total]

def add (h : r ≤ b) (f : Run A b (k+1) → ℝ) (u : Word A b) (w : Run A b (k+1)) :=
  mass p u * seam p (finish h u) (start h (w 0)) * f w

theorem add_sum (hp : p.Positive) (h : r ≤ b) (f : Run A b (k+1) → ℝ) :
    ∑ u, ∑ w, add p h f u w = ∑ w, f w := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold add
  rw [←Finset.sum_mul,outgoing p hp,one_mul]

theorem add_error (hp : p.Positive) (h : r ≤ b) (f g : Run A b (k+1) → ℝ) :
    ∑ u, ∑ w, |add p h f u w - add p h g u w| = ∑ w, |f w - g w| := by
  rw [←add_sum p hp h (fun w => |f w - g w|)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  unfold add
  rw [←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (mass_nn p _) (seam_nn p _ _))]

theorem probability (hp : p.Positive) (h : r ≤ b) (k : ℕ) :
    ∑ w : Run A b (k+1), model p h w = 1 := by
  induction k with
  | zero =>
    simp only [init]
    exact actual_sum p _ _
  | succ k ih =>
    rw [split]
    simp only [step]
    exact (add_sum p hp h (fun w : Run A b (k+1) => model p h w)).trans ih

end Bind
end CutOverlaps.Dictionary.MetricCode
end

/-! The segment alphabet splits into the two exterior strings
and the middle word with no choices or omitted outcomes. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*} {k n r : ℕ}

def pad (n r : ℕ) := r+n+r

theorem enough (n r : ℕ) : r ≤ pad n r := Nat.le_add_left _ _

def put (A : Type*) (n r : ℕ) : Edge A r × Word A n ≃ Word A (pad n r) :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((LocalRatio.join A r n).prodCongr (Equiv.refl _)).trans
          (LocalRatio.join A (r+n) r))))

theorem put_eq (e : Edge A r) (v : Word A n) :
    put A n r (e,v) = Fin.append (Fin.append e.1 v) e.2 := rfl

theorem edge_put (e : Edge A r) (v : Word A n) :
    edge (enough n r) (put A n r (e,v)) = e := by
  rw [put_eq]
  refine Prod.ext ?_ ?_
  · funext i
    exact (Fin.append_left _ _ (Fin.castAdd n i)).trans (Fin.append_left _ _ i)
  funext i
  refine Eq.trans ?_ (Fin.append_right (Fin.append e.1 v) e.2 i)
  unfold edge finish
  exact congrArg (Fin.append (Fin.append e.1 v) e.2) (Fin.ext (by
    simp only [Fin.val_natAdd,pad];omega))

def frames (A : Type*) (k n r : ℕ) :
    (Fin k → Edge A r) × Run A n k ≃ Run A (pad n r) k :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    ((Equiv.refl _).arrowCongr (put A n r))

theorem frames_eq (E : Fin k → Edge A r) (w : Run A n k) (i) :
    frames A k n r (E,w) i = put A n r (E i,w i) := rfl

theorem edges (E : Fin k → Edge A r) (w : Run A n k) :
    edge (enough n r) ∘ frames A k n r (E,w) = E :=
  funext fun i => edge_put (E i) (w i)

end Bind
end CutOverlaps.Dictionary.MetricCode
end

/-! Each additional cut incurs at most one fresh copy of the
one-cut error, with no loss proportional to a likelihood bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

omit [MeasurableSingletonClass A] in
theorem fresh (ok : LocalRatio.Accurate p r η) (h : r ≤ b) (k : ℕ) :
    (∑ u : Word A b, ∑ w : Run A b (k+1), |actual p (Fin.cons u w) -
      add p h (actual p) u w|) ≤ η := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) (ok h (head_le h k))
  rw [← Equiv.sum_comp (pack A b (k+1))]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold actual add
  rw [pack_cons,first h,mul_right_comm (mass p u) (seam p _ _)]
  rfl

theorem error (hp : p.Positive) (ok : LocalRatio.Accurate p r η) (h : r ≤ b) (k : ℕ) :
    (∑ w : Run A b (k+1), |actual p w - model p h w|) ≤ k * η := by
  induction k with
  | zero => simp [init]
  | succ k ih =>
    rw [split,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ) * η)]
    have tail := (add_error p hp h (actual p) (model p h) (k := k)).le.trans ih
    refine le_trans ?_ (add_le_add (fresh p ok h k) tail)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [step]
    exact abs_sub_le _ _ _

end Bind
end CutOverlaps.Dictionary.MetricCode
end

/-! Each middle string has its exact stationary law conditional
on the two strings framing that same segment. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

def row (n : ℕ) (e : Edge A r) := ∑ v : Word A n, mass p (put A n r (e,v))

def inside (e : Edge A r) (v : Word A n) := mass p (put A n r (e,v)) / row p n e

def outside (n : ℕ) (E : Fin (k+1) → Edge A r) :=
  links p k E * ∏ i, row p n (E i)

omit [MeasurableSingletonClass A] in
theorem row_nn (n : ℕ) (e : Edge A r) : 0 ≤ row p n e :=
  Finset.sum_nonneg fun _ _ => mass_nn p _

omit [MeasurableSingletonClass A] in
theorem inside_nn (e : Edge A r) (v : Word A n) : 0 ≤ inside p e v :=
  div_nonneg (mass_nn p _) (row_nn p _ _)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem links_nn (E : Fin (k+1) → Edge A r) : 0 ≤ links p k E := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [links]
    exact mul_nonneg (seam_nn p _ _) (ih _)

omit [MeasurableSingletonClass A] in
theorem outside_nn (n : ℕ) (E : Fin (k+1) → Edge A r) : 0 ≤ outside p n E :=
  mul_nonneg (links_nn p E) (Finset.prod_nonneg fun _ _ => row_nn p _ _)

variable [Nonempty A]

theorem row_pos (hp : p.Positive) (n : ℕ) (e : Edge A r) : 0 < row p n e :=
  Finset.sum_pos (fun _ _ => mass_pos p hp _) Finset.univ_nonempty

theorem inside_one (hp : p.Positive) (n : ℕ) (e : Edge A r) :
    ∑ v : Word A n, inside p e v = 1 := by
  unfold inside
  rw [←Finset.sum_div]
  exact div_self (row_pos p hp n e).ne'

theorem row_inside (hp : p.Positive) (e : Edge A r) (v : Word A n) :
    row p n e * inside p e v = mass p (put A n r (e,v)) :=
  mul_div_cancel₀ _ (row_pos p hp n e).ne'

theorem independent (hp : p.Positive) (E : Fin (k+1) → Edge A r) (w : Run A n (k+1)) :
    model p (enough n r) (frames A (k+1) n r (E,w)) =
      outside p n E * ∏ i, inside p (E i) (w i) := by
  unfold model outside
  rw [edges,mul_assoc,← Finset.prod_mul_distrib]
  simp only [row_inside p hp,frames_eq]

end Bind
end CutOverlaps.Dictionary.MetricCode
end

/-! Identification of the actual joint law with consecutive
observations of a single two-sided sample. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*}

def runs (b k : ℕ) (x : Path A) : Run A b k :=
  fun i => block 0 b (shift (b*i.val : ℕ) x)

theorem runs_tail (b k : ℕ) (x : Path A) :
    Fin.tail (runs b (k+1) x) = runs b k (shift b x) := by
  funext i
  change block 0 b (shift (b*(i.val+1) : ℕ) x) =
    block 0 b (shift (b*i.val : ℕ) (shift b x))
  funext j
  simp only [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,Nat.mul_succ,Nat.cast_add]
  congr 1
  omega

theorem pack_runs (b k : ℕ) (x : Path A) :
    pack A b k (runs b k x) = block 0 (size b k) x := by
  induction k generalizing x with
  | zero =>
    change (_ : Word A 0) = _
    exact Subsingleton.elim _ _
  | succ k ih =>
    rw [pack_succ,runs_tail,ih]
    have head : runs b (k+1) x 0 = block 0 b x := by
      simp only [runs,Fin.val_zero,Nat.mul_zero,Nat.cast_zero,
        MobiusOverlaps.Cuts.shift_zero,id_eq]
    rw [head]
    funext i
    refine Fin.addCases (m := b) (n := size b k) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left];rfl
    rw [Fin.append_right]
    simp only [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,Fin.val_natAdd]
    congr 1
    omega

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (p : Process A)
    {b k : ℕ}

theorem expected (f : Run A b k → ℝ) :
    (∫ x, f (runs b k x) ∂p.law) = ∑ w, actual p w * f w := by
  have e (x : Path A) : runs b k x = (pack A b k).symm (block 0 (size b k) x) :=
    (pack A b k).eq_symm_apply.mpr (pack_runs b k x)
  simp only [e]
  rw [now p (fun v => f ((pack A b k).symm v)), ← Equiv.sum_comp (pack A b k)]
  simp only [Equiv.symm_apply_apply, actual]

end Bind
end CutOverlaps.Dictionary.MetricCode
end

/-! Any fixed number of adjacent segments allows a conditionally
independent approximation. The common edge length depends only on the
number of cuts and on the requested error, not on the middle length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Bind
open Forecast LocalRatio
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

theorem outside_total (hp : p.Positive) (n r k : ℕ) :
    ∑ E : Fin (k+1) → Edge A r, outside p n E = 1 := by
  have h := probability p hp (enough n r) k
  rw [← Equiv.sum_comp (frames A (k+1) n r),Fintype.sum_prod_type] at h
  refine Eq.trans (Finset.sum_congr rfl fun E _ => ?_) h
  simp only [independent p hp,← Finset.mul_sum]
  rw [←Fintype.prod_sum (fun i v => inside p (E i) (v : Word A n))]
  simp only [inside_one p hp,Finset.prod_const_one,mul_one]

def variation (n r k : ℕ) :=
  ∑ E : Fin (k+1) → Edge A r, ∑ w : Run A n (k+1),
    |actual p (frames A (k+1) n r (E,w)) - outside p n E * ∏ i, inside p (E i) (w i)|

theorem variation_le (hp : p.Positive) (ok : LocalRatio.Accurate p r η) (n k : ℕ) :
    variation p n r k ≤ k * η := by
  have h := error p hp ok (enough n r) k
  rw [← Equiv.sum_comp (frames A (k+1) n r),Fintype.sum_prod_type] at h
  simpa only [variation,independent p hp] using h

theorem approximate (hp : p.Positive) (k : ℕ) (pe : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, variation p n r k ≤ η := by
  have h : 0 < η / ((k:ℝ)+1) := by positivity
  filter_upwards [localize p hp h] with r bound
  intro n
  refine (variation_le p hp bound n k).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end Bind
end CutOverlaps.Dictionary.MetricCode
end
