import CutOverlaps.RotationRepeatedTrials

/-! A finite density for any two comparable probability laws. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C F : Cells Ω}
    {f g : Ω → ℝ} {D ε : ℝ}

def ratio (C : Cells Ω) (x : Ω) :=
  P.real (C.atPoint x) / Q.real (C.atPoint x)

def clipped (C : Cells Ω) (D : ℝ) (x : Ω) := min D (ratio P Q C x)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem known (C : Cells Ω) : C.Known (ratio P Q C) := by
  intro x y h
  rw [ratio,ratio,C.stable h]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem read (C : Cells Ω) (D : ℝ) : C.Known (clipped P Q C D) :=
  (known P Q C).comp (min D)

omit [IsProbabilityMeasure P] in
theorem atom (ac : P ≪ Q) (C : Cells Ω) (x : Ω) :
    Q.real (C.atPoint x) * ratio P Q C x = P.real (C.atPoint x) := by
  unfold ratio
  by_cases zero : Q.real (C.atPoint x) = 0
  · have null := ac ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp zero)
    rw [zero,zero_mul,measureReal_def,null,ENNReal.toReal_zero]
  exact mul_div_cancel₀ _ zero

omit [IsProbabilityMeasure P] in
theorem integrate (h : C.Known f) (x : Ω) :
    ∫ y in C.atPoint x, f y ∂P = P.real (C.atPoint x) * f x := by
  have eq : EqOn f (fun _ => f x) (C.atPoint x) := fun _ hy => h x _ hy
  rw [setIntegral_congr_fun (C.meas x) eq,setIntegral_const,smul_eq_mul]

theorem change (ac : P ≪ Q) (h : C.Known f) :
    (∫ x, ratio P Q C x * f x ∂Q) = ∫ x, f x ∂P := by
  have g := (known P Q C).mul h
  rw [←setIntegral_univ,←setIntegral_univ (μ := P),C.integral_sum Q MeasurableSet.univ
    (g.integrable Q),C.integral_sum P MeasurableSet.univ (h.integrable P)]
  refine Finset.sum_congr rfl fun B hb => ?_
  obtain ⟨x,rfl⟩ := C.represented hb
  rw [univ_inter,integrate Q g,integrate P h,←mul_assoc,atom P Q ac]

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! The bounded likelihood ratio maximizes a quadratic functional.
Its energy gain between nested observations pays for the L² change. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C F : Cells Ω}
    {f g : Ω → ℝ} {D ε : ℝ}

def energy (f : Ω → ℝ) := 2*(∫ x, f x ∂P) - ∫ x, f x^2 ∂Q

def gain (C : Cells Ω) (f : Ω → ℝ) (x : Ω) := 2 * (ratio P Q C x * f x) - f x^2

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem gain_known (h : C.Known f) : C.Known (gain P Q C f) :=
  ((Known.const C 2).mul ((known P Q C).mul h)).sub (h.comp (·^2))

theorem as_integral (ac : P ≪ Q) (h : C.Known f) :
    energy P Q f = ∫ x, gain P Q C f x ∂Q := by
  have k := ((known P Q C).mul h).integrable Q
  rw [energy,←change P Q ac h]
  unfold gain
  rw [integral_sub (k.const_mul 2) ((h.comp (·^2)).integrable Q),integral_const_mul]

omit [IsProbabilityMeasure Q] in
theorem majorized (C : Cells Ω) (D : ℝ) : energy P Q (clipped P Q C D) ≤ 2*D := by
  have le := integral_mono ((read P Q C D).integrable P) (integrable_const D)
    (show clipped P Q C D ≤ fun _ => D from fun x => min_le_left _ _)
  rw [integral_const,probReal_univ,one_smul] at le
  exact (sub_le_self _ (integral_nonneg (fun _ => sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left le (by norm_num))

theorem point {u w D : ℝ} (h : w ≤ D) :
    (min D u - w)^2 ≤
      (2*(u*min D u) - (min D u)^2) - (2*(u*w) - w^2) := by
  rcases le_total D u with hi|lo
  · rw [min_eq_left hi]
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
  rw [min_eq_right lo]
  linarith

theorem growth (ac : P ≪ Q) (nested : F.refines C) (D : ℝ) :
    (∫ x, (clipped P Q F D x - clipped P Q C D x)^2 ∂Q) ≤
      energy P Q (clipped P Q F D) - energy P Q (clipped P Q C D) := by
  have one := read P Q F D
  have two := (read P Q C D).mono nested
  rw [as_integral P Q ac one,as_integral P Q ac two,←integral_sub
    ((gain_known P Q one).integrable Q) ((gain_known P Q two).integrable Q)]
  exact integral_mono (((one.sub two).comp (·^2)).integrable Q)
    (((gain_known P Q one).sub (gain_known P Q two)).integrable Q)
    (fun _ => point (min_le_left _ _))

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform absolute continuity removes the clipping at every finite
resolution, without any bound on the full likelihood ratio. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C F : Cells Ω}
    {f g : Ω → ℝ} {D ε : ℝ}

theorem tail (ac : P ≪ Q) (control : ∀ S, MeasurableSet S → P.real S ≤ D*Q.real S + ε)
    (C : Cells Ω) :
    (∫ x, |ratio P Q C x - clipped P Q C D x| ∂Q) ≤ ε := by
  let S := {x | D < ratio P Q C x}
  have fixed : Forecast.fixed C S := by
    intro x hx y hy
    exact (show D < ratio P Q C x from hx).trans_eq ((known P Q C) x y hy).symm
  have mark : C.Known (Ballot.mark S) := Visit.flag_known fixed
  have eq : (fun x => |ratio P Q C x - clipped P Q C D x|) =
      fun x => ratio P Q C x * Ballot.mark S x - D * Ballot.mark S x := by
    funext x
    by_cases hx : x ∈ S
    · have gt : D < ratio P Q C x := hx
      rw [clipped,min_eq_left gt.le,abs_of_pos (sub_pos.mpr gt),Ballot.mark_value hx,mul_one,mul_one]
    have le : ratio P Q C x ≤ D := le_of_not_gt hx
    rw [clipped,min_eq_right le,sub_self,abs_zero,Ballot.mark,
      indicator_of_notMem hx,mul_zero,mul_zero,sub_zero]
  rw [eq,integral_sub (((known P Q C).mul mark).integrable Q)
    ((mark.integrable Q).const_mul D),integral_const_mul,
    change P Q ac mark,Ballot.mark_mean P fixed.meas,Ballot.mark_mean Q fixed.meas]
  exact sub_le_iff_le_add'.mpr (control _ fixed.meas)

theorem tiny (h : C.Known f) (pe : 0 < ε) (low : (∫ x, f x^2 ∂Q) ≤ ε^2) :
    (∫ x, |f x| ∂Q) ≤ ε := by
  have le : ∀ x, 2*ε*|f x| ≤ f x^2+ε^2 := by
    intro x
    have a := sq_nonneg (|f x|-ε)
    rw [sub_sq,sq_abs] at a
    linarith only [a]
  have bound := integral_mono (((h.comp abs).integrable Q).const_mul (2*ε))
    (((h.comp (·^2)).integrable Q).add (integrable_const (ε^2))) le
  simp only [Pi.add_apply] at bound
  rw [integral_const_mul,integral_add ((h.comp (·^2)).integrable Q) (integrable_const _),
    integral_const,probReal_univ,one_smul] at bound
  exact le_of_mul_le_mul_left (by linarith only [bound,low]) (by positivity : (0:ℝ)<2*ε)

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform stabilization on all finite intermediate observations.
The proof uses a bounded energy supremum and absolute continuity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C F : Cells Ω}
    {f g : Ω → ℝ} {D ε : ℝ}

theorem monotone (ac : P ≪ Q) (nested : F.refines C) (D : ℝ) :
    energy P Q (clipped P Q C D) ≤ energy P Q (clipped P Q F D) :=
  sub_nonneg.mp ((integral_nonneg fun _ => sq_nonneg _).trans (growth P Q ac nested D))

theorem difference (ac : P ≪ Q) (nested : F.refines C)
    (control : ∀ S, MeasurableSet S → P.real S ≤ D*Q.real S + ε) (pe : 0 < ε)
    (low : energy P Q (clipped P Q F D) - energy P Q (clipped P Q C D) ≤ ε^2) :
    (∫ x, |ratio P Q F x-ratio P Q C x| ∂Q) ≤ ε+ε+ε := by
  have r := known P Q F
  have s := (known P Q C).mono nested
  have u := read P Q F D
  have v := (read P Q C D).mono nested
  have chain (x : Ω) : |ratio P Q F x-ratio P Q C x| ≤
      |ratio P Q F x-clipped P Q F D x| + |clipped P Q F D x-clipped P Q C D x| +
        |ratio P Q C x-clipped P Q C D x| := by
    rw [abs_sub_comm (ratio P Q C x)]
    exact (abs_sub_le _ (clipped P Q C D x) _).trans
      (add_le_add_left (abs_sub_le _ _ _) _)
  have ir := ((r.sub u).comp abs).integrable Q
  have is := ((u.sub v).comp abs).integrable Q
  have it := ((s.sub v).comp abs).integrable Q
  have le := integral_mono (((r.sub s).comp abs).integrable Q) ((ir.add is).add it) chain
  have le := le.trans_eq (integral_add (ir.add is) it)
  have le := le.trans_eq (congrArg (· + ∫ x, |ratio P Q C x-clipped P Q C D x| ∂Q)
    (integral_add ir is))
  exact le.trans (add_le_add (add_le_add (tail P Q ac control F)
    (tiny Q (u.sub v) pe ((growth P Q ac nested D).trans low))) (tail P Q ac control C))

theorem uniform (ac : P ≪ Q) (T : ℕ → Cells Ω)
    (nested : ∀ i j, i ≤ j → (T j).refines (T i)) (pe : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ F : Cells Ω, F.refines (T r) → (∃ j, (T j).refines F) →
      (∫ x, |ratio P Q F x - ratio P Q (T r) x| ∂Q) ≤ ε := by
  let a := ε/3
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨D,big,control⟩ := truncate ac pa
  let f (i : ℕ) := energy P Q (clipped P Q (T i) D)
  have top : BddAbove (Set.range f) := by
    refine ⟨2*D,?_⟩
    rintro _ ⟨i,rfl⟩
    exact majorized P Q _ _
  obtain ⟨_,⟨i,rfl⟩,close⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self _ (sq_pos_of_pos pa))
  filter_upwards [eventually_ge_atTop i] with r le
  intro F h more
  obtain ⟨j,fine⟩ := more
  rw [show ε = a+a+a by unfold a;ring]
  refine difference P Q ac h (fun _ hm => control.event (zero_le_one.trans big) pa.le hm) pa ?_
  have one : energy P Q (clipped P Q F D) ≤ sSup (Set.range f) :=
    (monotone P Q ac fine D).trans (le_csSup top (mem_range_self j))
  have two : f i ≤ f r := monotone P Q ac (nested _ _ le) D
  change _ - f r ≤ _
  linarith only [one,two,close]

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! Finite partitions recording the words before and after a cut. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

def start (h : a ≤ n) (v : Word A n) : Word A a :=
  fun i => v ⟨i.val,i.isLt.trans_le h⟩

def finish (h : a ≤ n) (v : Word A n) : Word A a :=
  fun i => v ⟨i.val + (n-a),by omega⟩

def past (m : ℕ) (x : Path A) := block 0 m (shift (-(m:ℤ)) x)

def box (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (m n : ℕ) :=
  ((words A m).pull (shift (-(m:ℤ))) (measurable_shift _)).pair (words A n)

def window (u : Word A m) (v : Word A n) : Set (Path A) :=
  {x | past m x = u ∧ block 0 n x = v}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem two_sides (ha : a ≤ m) (hb : b ≤ n) (x : Path A) :
    finish ha (past m x) = past a x ∧ start hb (block 0 n x) = block 0 b x := by
  refine ⟨?_,rfl⟩
  funext i
  simp only [finish,past,MobiusOverlaps.Cuts.shift,MobiusOverlaps.Cuts.block]
  congr 1
  omega

theorem nested (ha : a ≤ m) (hb : b ≤ n) : (box A m n).refines (box A a b) := by
  intro x y hy
  change past m y = past m x ∧ block 0 n y = block 0 n x at hy
  change past a y = past a x ∧ block 0 b y = block 0 b x
  rw [← (two_sides ha hb y).1,← (two_sides ha hb y).2,hy.1,hy.2]
  exact two_sides ha hb x

omit [Fintype A] in
theorem window_meas (u : Word A m) (v : Word A n) : MeasurableSet (window u v) :=
  ((measurable_shift (-(m:ℤ))) (cylinder_measurable 0 u)).inter (cylinder_measurable 0 v)

theorem at_window {x : Path A} (h : x ∈ window u v) : (box A m n).atPoint x = window u v := by
  change window (past m x) (block 0 n x) = _
  rw [h.1,h.2]

theorem boundary (ha : a ≤ m) (hb : b ≤ n) {x : Path A} (h : x ∈ window u v) :
    (box A a b).atPoint x = window (finish ha u) (start hb v) := by
  rw [←h.1,←h.2,(two_sides ha hb x).1,(two_sides ha hb x).2]
  rfl

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! The cut-law likelihood ratio is a function only of the two
adjacent strings, with a product denominator. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

def mass (u : Word A m) := p.law.real (cylinder 0 u)

def seam (u : Word A m) (v : Word A n) :=
  mass p (Fin.append u v) / (mass p u * mass p v)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem mass_nn (u : Word A m) : 0 ≤ mass p u := measureReal_nonneg

theorem mass_pos (hp : p.Positive) (u : Word A m) : 0 < mass p u := p.cylinder_pos hp u

omit [MeasurableSingletonClass A] [Fintype A] in
theorem seam_nn (u : Word A m) (v : Word A n) : 0 ≤ seam p u v :=
  div_nonneg (mass_nn p _) (mul_nonneg (mass_nn p _) (mass_nn p _))

def join (A : Type*) (m n : ℕ) : Word A m × Word A n ≃ Word A (m+n) where
  toFun z := Fin.append z.1 z.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd m i))
  left_inv _ := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
  right_inv _ := Fin.append_castAdd_natAdd

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem join_past (m n : ℕ) (x : Path A) :
    (join A m n).symm (block 0 (m+n) (shift (-(m:ℤ)) x)) =
      (past m x,block 0 n x) := by
  refine Prod.ext rfl ?_
  change (fun i : Fin n => block 0 (m+n) (shift (-(m:ℤ)) x) (Fin.natAdd m i)) = _
  funext i
  simp only [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,Fin.val_natAdd]
  congr 1
  omega

omit [Fintype A] in
theorem real_window (u : Word A m) (v : Word A n) :
    p.law.real (window u v) = mass p (Fin.append u v) := by
  have eq : window u v = shift (-(m:ℤ)) ⁻¹' cylinder 0 (Fin.append u v) := by
    ext x
    change past m x = u ∧ block 0 n x = v ↔
      block 0 (m+n) (shift (-(m:ℤ)) x) = join A m n (u,v)
    rw [← (join A m n).symm.injective.eq_iff,join_past,Equiv.symm_apply_apply,Prod.mk.injEq]
  rw [eq,p.shift_measure (cylinder_measurable 0 _)]
  rfl

omit [Fintype A] in
theorem joint_window (u : Word A m) (v : Word A n) :
    (joint p.law 0).real (window u v) = mass p u * mass p v := by
  have eq : splice 0 ⁻¹' window u v =
      (shift (-(m:ℤ)) ⁻¹' cylinder 0 u) ×ˢ cylinder 0 v := by
    ext ⟨x,y⟩
    change (past m (splice 0 (x,y)) = u ∧ block 0 n (splice 0 (x,y)) = v) ↔
      past m x = u ∧ block 0 n y = v
    have before : past m (splice 0 (x,y)) = past m x := by
      funext i
      simp only [past,MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,splice]
      rw [if_pos (by omega)]
    rw [before,← Nat.cast_zero (R := ℤ),after_splice]
  rw [MobiusOverlaps.Cuts.joint,measureReal_def,Measure.map_apply (measurable_splice _) (window_meas _ _),eq]
  exact (measureReal_prod_prod _ _).trans
    (congrArg (· * mass p v) (p.shift_measure (cylinder_measurable 0 u) _))

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! Finite sums for genuine and independently cut observations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

theorem observe {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [Fintype I]
    [MeasurableSingletonClass I] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : Ω → I} (h : Measurable T) (f : I → ℝ) :
    (∫ x, f (T x) ∂μ) = ∑ i, μ.real (T ⁻¹' {i}) * f i := by
  rw [← integral_map h.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [map_measureReal_apply h (measurableSet_singleton _),smul_eq_mul]

theorem now (f : Word A n → ℝ) :
    (∫ x, f (block 0 n x) ∂p.law) = ∑ v, mass p v * f v :=
  observe p.law (measurable_block _ _) f

theorem ago (f : Word A m → ℝ) :
    (∫ x, f (past m x) ∂p.law) = ∑ u, mass p u * f u := by
  have h : Measurable (past (A := A) m) := (measurable_block _ _).comp (measurable_shift _)
  rw [observe p.law h f]
  exact Finset.sum_congr rfl fun u _ =>
    congrArg (· * f u) (p.shift_measure (cylinder_measurable 0 u) (-(m:ℤ)))

theorem total (m : ℕ) : ∑ u : Word A m, mass p u = 1 := by
  simpa using (now p (fun _ : Word A m => (1:ℝ))).symm

theorem both (μ : Measure (Path A)) [IsFiniteMeasure μ] (f : Word A m → Word A n → ℝ) :
    (∫ x, f (past m x) (block 0 n x) ∂μ) = ∑ u, ∑ v, μ.real (window u v) * f u v := by
  let T : Path A → Word A m × Word A n := fun x => (past m x,block 0 n x)
  have h : Measurable T :=
    ((measurable_block _ _).comp (measurable_shift _)).prodMk (measurable_block _ _)
  have e := observe μ h (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type] at e
  refine e.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  have eq : T ⁻¹' {(u,v)} = window u v := by
    ext x
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  rw [eq]

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! The finite likelihood correction has exactly normalized rows. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

theorem sum_start (h : a ≤ n) (f : Word A a → ℝ) :
    ∑ v : Word A n, mass p v * f (start h v) = ∑ u, mass p u * f u := by
  rw [← now p (fun v => f (start h v)),← now p f]
  rfl

theorem sum_finish (h : a ≤ n) (f : Word A a → ℝ) :
    ∑ v : Word A n, mass p v * f (finish h v) = ∑ u, mass p u * f u := by
  rw [← ago p (fun v => f (finish h v)),← ago p f]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    congrArg f (two_sides h h x).1)

theorem sum_left (m : ℕ) (v : Word A n) :
    ∑ u : Word A m, mass p (Fin.append u v) = mass p v := by
  let f := fun w => if w = v then (1:ℝ) else 0
  have e := (both p.law (fun _ : Word A m => f)).symm.trans (now p f)
  simpa [real_window,f] using e

theorem sum_right (n : ℕ) (u : Word A m) :
    ∑ v : Word A n, mass p (Fin.append u v) = mass p u := by
  let f := fun w => if w = u then (1:ℝ) else 0
  have e := (both p.law (fun w (_ : Word A n) => f w)).symm.trans (ago p f)
  rw [Finset.sum_comm] at e
  simpa [real_window,f] using e

theorem outgoing (hp : p.Positive) (h : a ≤ m) (v : Word A n) :
    ∑ u : Word A m, mass p u * seam p (finish h u) v = 1 := by
  rw [sum_finish p h (fun w => seam p w v)]
  calc
    _ = ∑ w : Word A a, mass p (Fin.append w v) / mass p v := by
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold seam
      have hw := (mass_pos p hp w).ne'
      have hv := (mass_pos p hp v).ne'
      field_simp
    _ = 1 := by rw [←Finset.sum_div,sum_left,div_self (mass_pos p hp v).ne']

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end

/-! A uniform local cut approximation for every pair of long
adjacent finite words. The error is measured in unhalved total variation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace LocalRatio
open Forecast
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {m n a b r : ℕ} {u : Word A m} {v : Word A n} {η : ℝ}

theorem density (m n : ℕ) (x : Path A) :
    ratio p.law (joint p.law 0) (box A m n) x = seam p (past m x) (block 0 n x) := by
  unfold ratio
  rw [at_window (u := past m x) (v := block 0 n x) ⟨rfl,rfl⟩,real_window,joint_window]
  rfl

def Accurate (r : ℕ) (η : ℝ) :=
  ∀ {m n : ℕ} (ha : r ≤ m) (hb : r ≤ n),
    (∑ u : Word A m, ∑ v : Word A n, |mass p (Fin.append u v) -
      mass p u * mass p v * seam p (finish ha u) (start hb v)|) ≤ η

theorem localize (hp : p.Positive) (pe : 0 < η) :
    ∀ᶠ r : ℕ in atTop, Accurate p r η := by
  let Q := joint p.law 0
  filter_upwards [uniform p.law Q p.reverse_cut (fun i => box A i i)
    (fun _ _ h => nested h h) pe] with r bound
  intro m n ha hb
  have e := bound (box A m n) (nested ha hb)
    ⟨m+n,nested (Nat.le_add_right _ _) (Nat.le_add_left _ _)⟩
  let f := fun (u : Word A m) (v : Word A n) =>
    |seam p u v - seam p (finish ha u) (start hb v)|
  have eq : (fun x => |ratio p.law Q (box A m n) x - ratio p.law Q (box A r r) x|) =
      fun x => f (past m x) (block 0 n x) := by
    funext x
    unfold Q f
    rw [density,density,(two_sides ha hb x).1,(two_sides ha hb x).2]
  rw [eq,both Q f] at e
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_)) e
  have pos := mul_pos (mass_pos p hp u) (mass_pos p hp v)
  unfold Q f
  rw [joint_window,show mass p u * mass p v * |_ - _| =
    |mass p u * mass p v * (seam p u v - seam p (finish ha u) (start hb v))| by
      rw [abs_mul,abs_of_pos pos],mul_sub,show mass p u * mass p v *
    seam p u v = mass p (Fin.append u v) from mul_div_cancel₀ _ pos.ne']

end LocalRatio
end CutOverlaps.Dictionary.MetricCode
end
