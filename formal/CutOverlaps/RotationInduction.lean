import CutOverlaps.RotationWordLaws

/-! Finite image probabilities, retaining all multiplicities. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}

def image (f : X → Y) (u : X → ℝ) (y : Y) :=
  ∑ x, if f x = y then u x else 0

omit [Fintype Y] in
theorem image_nn (f : X → Y) (hu : law u) (y : Y) : 0 ≤ image f u y := by
  refine Finset.sum_nonneg fun x _ => ?_
  split
  · exact hu.1 x
  exact le_rfl

theorem image_mean (f : X → Y) (u : X → ℝ) (g : Y → ℝ) :
    mean (image f u) g = mean u (g ∘ f) := by
  unfold mean image
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem image_law (f : X → Y) (hu : law u) : law (image f u) := by
  refine ⟨image_nn f hu,?_⟩
  unfold image
  rw [Finset.sum_comm]
  simpa using hu.2

theorem image_cost (f : X → Y) (u : X → ℝ) (S : Set Y) :
    cost (image f u) S = mean u (fun x => if f x ∈ S then 1 else 0) := by
  have eq := image_mean f u (fun y => if y ∈ S then (1:ℝ) else 0)
  simpa only [mean,cost,mul_ite,mul_one,mul_zero,Function.comp_apply] using eq

omit [Fintype Y] in
theorem image_live (f : X → Y) {y : Y} (h : image f u y ≠ 0) :
    ∃ x, u x ≠ 0 ∧ f x = y := by
  by_contra! zero
  apply h
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases z : u x = 0
  · simp [z]
  rw [if_neg (zero x z)]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Deletion of a set of probability at most one half costs a
factor at most two in the density of the remaining probability. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}

def trim (u : X → ℝ) (T : Set X) (x : X) :=
  (u x - if x ∈ T then u x else 0) / (1 - cost u T)

theorem trim_zero (u : X → ℝ) {x : X} (hx : x ∈ T) : trim u T x = 0 := by
  rw [trim,if_pos hx,sub_self,zero_div]

theorem trim_law (hu : law u) (low : cost u T ≤ 1/2) : law (trim u T) := by
  have pos : 0 < 1 - cost u T := by linarith only [low]
  refine ⟨fun x => div_nonneg ?_ pos.le,?_⟩
  · split
    · exact sub_nonneg.mpr le_rfl
    exact sub_nonneg.mpr (hu.1 _)
  unfold trim
  rw [←Finset.sum_div,Finset.sum_sub_distrib,hu.2]
  exact div_self pos.ne'

theorem trim_le (hu : law u) (low : cost u T ≤ 1/2) (x : X) :
    trim u T x ≤ 2 * u x := by
  have pos : 0 < 1 - cost u T := by linarith only [low]
  by_cases h : x ∈ T
  · rw [trim_zero _ h]; exact mul_nonneg (by norm_num) (hu.1 x)
  rw [trim,if_neg h,sub_zero,div_le_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_left low (hu.1 x)]

theorem cost_ge (hu : law u) {x : X} (hx : x ∈ T) : u x ≤ cost u T := by
  have nn (i : X) (_ : i ∈ Finset.univ) : 0 ≤ if i ∈ T then u i else 0 := by
    split
    · exact hu.1 i
    exact le_rfl
  simpa only [if_pos hx] using Finset.single_le_sum nn (Finset.mem_univ x)

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Greedy packing of probabilities with the requested property.
The proof below adds a new term only when a fresh atom is saturated. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}

def mix (a : I → ℝ) (q : I → X → ℝ) (x : X) := ∑ i, a i * q i x

def assembled (P : (X → ℝ) → Prop) (u : X → ℝ) :=
  ∃ (k : ℕ) (a : Fin k → ℝ) (q : Fin k → X → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i, law (q i)) ∧ (∀ i, P (q i)) ∧ u = mix a q

theorem assembled.zero (P : (X → ℝ) → Prop) : assembled P 0 := by
  refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  ext x
  simp [mix]

theorem assembled.nn (h : assembled P u) (x : X) : 0 ≤ u x := by
  obtain ⟨_,a,q,pos,prob,_,rfl⟩ := h
  exact Finset.sum_nonneg fun i _ => mul_nonneg (pos i) ((prob i).1 x)

theorem assembled.add (h : assembled P u) (pos : 0 < t) (hv : law v) (ok : P v) :
    assembled P (fun x => t*v x + u x) := by
  obtain ⟨k,a,q,nonneg,prob,good,rfl⟩ := h
  refine ⟨k+1,Fin.cons t a,Fin.cons v q,?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero];exact pos.le
    rw [Fin.cons_succ];exact nonneg j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero];exact hv
    rw [Fin.cons_succ];exact prob j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero];exact ok
    rw [Fin.cons_succ];exact good j
  funext x
  simp only [mix,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero]

theorem mix_total {q : I → X → ℝ} (h : ∀ i, law (q i)) (a : I → ℝ) :
    ∑ x, mix a q x = ∑ i, a i := by
  unfold mix
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,fun i => (h i).2,mul_one]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! A law on a single label is enough at every scale. Passing
from an independent product to the next scale incurs only the
factor two coming from one final restriction. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}
    {P : (Word A n → ℝ) → Prop}

abbrev Property (A : Type*) := (n : ℕ) → (Word A n → ℝ) → Prop

def advances (P Q : Property A) (l : ℕ) :=
  ∀ {n r k : ℕ} (E : Fin k → Edge A r) (q : Fin k → Word A n → ℝ) (V : Finset (Fin k)),
    (∀ i, law (q i)) → settled (P n) q Finset.univ V → l ≤ V.card →
    ∀ v, law v → (∀ z, v z ≤ 2 * image (word E) (product q) z) →
      Q (size (pad n r) k) v

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem propagate {P Q : Property A} {l : ℕ} (next : advances P Q l)
    (slots : selectable p τ l k r) (old : rich (mass p) τ (P n)) :
    rich (mass p) (1/8) (Q (size (pad n r) (k+1))) := by
  intro T low
  obtain ⟨E,q,V,prob,good,many,small⟩ := slots n _ old T low
  let u := image (word E) (product q)
  have hu : law u := image_law _ (product_law prob)
  have le : cost u T ≤ 1/2 := by
    unfold u
    rw [image_cost]
    exact small
  have prob' := trim_law hu le
  exact ⟨_,prob',next E q V prob good many _ prob' (trim_le hu le),fun _ hx => trim_zero u hx⟩

omit [Nonempty A] in
theorem mass_law (n : ℕ) : law (fun w : Word A n => mass p w) :=
  ⟨mass_nn p,total p n⟩

theorem seed (hp : p.Positive) {q : Word A n → ℝ} (hq : law q) (ok : P q) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ rich (mass p) τ P := by
  obtain ⟨x,_,lo⟩ := Finset.exists_min_image (Finset.univ : Finset (Word A n))
    (mass p) Finset.univ_nonempty
  have pos := mass_pos p hp x
  refine ⟨min 1 (mass p x/2),lt_min zero_lt_one (half_pos pos),min_le_left _ _,
    fun T low => ⟨q,hq,ok,fun y hy => ?_⟩⟩
  exact False.elim ((not_le_of_gt (half_lt_self pos))
    ((lo y (Finset.mem_univ y)).trans ((cost_ge (mass_law p n) hy).trans
      (low.trans (min_le_right _ _)))))

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Greedy extraction uses only finite minimization. At each stage
one strictly decreases the support of the unfilled law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}

def room (u v : X → ℝ) := Finset.univ.filter fun x => v x < u x

theorem improve (yes : rich u s P) (hv : assembled P v) (le : v ≤ u)
    (low : ∑ x, v x < s) :
    ∃ w : X → ℝ, assembled P w ∧ w ≤ u ∧ (room u w).card < (room u v).card := by
  let T := {x | u x ≤ v x}
  have small : cost u T ≤ s := by
    refine (Finset.sum_le_sum (g := v) ?_).trans low.le
    intro x _
    split
    next h => exact h
    exact hv.nn _
  obtain ⟨q,hq,hp,hz⟩ := yes T small
  let R := Finset.univ.filter fun x => 0 < q x
  have active (x : X) : x ∈ R ↔ 0 < q x := by simp [R]
  have live : R.Nonempty := by
    by_contra no
    have empty (x : X) : q x = 0 := le_antisymm
      (le_of_not_gt fun h => no ⟨x,(active x).mpr h⟩) (hq.1 x)
    have h := hq.2
    simp [empty] at h
  obtain ⟨x,hx,least⟩ := Finset.exists_min_image R (fun y => (u y-v y)/q y) live
  have pos := (active x).mp hx
  have place : v x < u x := lt_of_not_ge fun h => pos.ne' (hz x h)
  let a := (u x-v x)/q x
  have pa : 0 < a := div_pos (sub_pos.mpr place) pos
  let w := fun y => a*q y + v y
  have under (y : X) : w y ≤ u y := by
    by_cases h : 0 < q y
    · exact le_sub_iff_add_le.mp ((le_div_iff₀ h).mp (least y ((active y).mpr h)))
    have z := le_antisymm (le_of_not_gt h) (hq.1 y)
    simpa only [w,z,mul_zero,zero_add] using le y
  have full : w x = u x := by
    unfold w a
    rw [div_mul_cancel₀ _ pos.ne',sub_add_cancel]
  refine ⟨w,hv.add pa hq hp,under,Finset.card_lt_card ?_⟩
  constructor
  · intro y hy
    have more : v y ≤ w y := le_add_of_nonneg_left (mul_nonneg pa.le (hq.1 y))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,more.trans_lt (Finset.mem_filter.mp hy).2⟩
  intro back
  have h := (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨Finset.mem_univ x,place⟩))).2
  exact (ne_of_lt h) full

theorem pack (hu : law u) (yes : rich u s P) :
    ∃ v, assembled P v ∧ v ≤ u ∧ s ≤ ∑ x, v x := by
  let Q (n : ℕ) := ∃ v, assembled P v ∧ v ≤ u ∧ (room u v).card = n
  have live : ∃ n, Q n := ⟨_,0,assembled.zero _,hu.1,rfl⟩
  obtain ⟨v,hv,le,eq⟩ := Nat.find_spec live
  refine ⟨v,hv,le,le_of_not_gt fun low => ?_⟩
  obtain ⟨w,hw,bound,less⟩ := improve yes hv le low
  exact (not_le_of_gt (less.trans_eq eq)) (Nat.find_min' live ⟨w,hw,bound,rfl⟩)

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! A single choice of geometry works for all induction steps.
The lengths grow at most geometrically although the requested
resolution may grow much faster. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}
    {P : (Word A n → ℝ) → Prop}

theorem lengths (n k r : ℕ) (hr : 0 < r) :
    ∃ b : ℕ → ℕ, ∃ C : ℕ, 2 ≤ C ∧ b 0 = Bind.size (pad n r) (k+1) ∧
      (∀ j, b (j+1) = Bind.size (pad (b j) r) (k+1)) ∧
      ∀ j, 0 < b j ∧ b j ≤ C^(j+1) := by
  let step := fun i => Bind.size (pad i r) (k+1)
  let b := fun j => step^[j+1] n
  let C := max 2 (max (step n) (3*(k+1)))
  have rule (j : ℕ) : b (j+1) = step (b j) := Function.iterate_succ_apply' _ _ _
  have live (j : ℕ) : r ≤ b j := by
    unfold b
    rw [Function.iterate_succ_apply']
    unfold step
    rw [size_eq,pad]
    exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨b,C,le_max_left _ _,rfl,rule,fun j => ⟨hr.trans_le (live j),?_⟩⟩
  induction j with
  | zero =>
    rw [zero_add,pow_one]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  | succ j ih =>
    rw [rule]
    unfold step
    rw [size_eq,pad,pow_succ]
    calc
      _ ≤ 3 * b j * (k+1) := Nat.mul_le_mul_right _ (by have := live j;omega)
      _ = b j * (3 * (k+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih ((le_max_right _ _).trans (le_max_right _ _))

theorem iterate (hp : p.Positive) {P : ℕ → Property A} {l : ℕ}
    (next : ∀ j, advances (P j) (P (j+1)) l) {q : Word A n → ℝ}
    (hq : law q) (ok : P 0 n q) :
    ∃ b : ℕ → ℕ, ∃ C : ℕ, 2 ≤ C ∧
      (∀ j, 0 < b j ∧ b j ≤ C^(j+1)) ∧
      ∀ j, rich (mass p) (1/8) (P (j+1) (b j)) := by
  obtain ⟨t,pos,small,first⟩ := seed p hp hq ok
  have pt : 0 < min t (1/8) := lt_min pos (by norm_num)
  obtain ⟨k,ok⟩ := (plan p hp pt ((min_le_left _ _).trans small) l).exists
  obtain ⟨r,slots,hr⟩ := (ok.and (eventually_gt_atTop 0)).exists
  obtain ⟨b,C,big,base,rule,low⟩ := lengths n k r hr
  refine ⟨b,C,big,low,fun j => ?_⟩
  induction j with
  | zero =>
    rw [base]
    exact propagate p (next 0) slots fun T h => first T (h.trans (min_le_left _ _))
  | succ j ih =>
    rw [rule]
    exact propagate p (next _) slots fun T h => ih T (h.trans (min_le_right _ _))

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! All scales are realized with one common domination constant,
including the last scale where an actual mixture is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}

structure Ensemble (u : X → ℝ) (P : (X → ℝ) → Prop) where
  k : ℕ
  a : Fin k → ℝ
  q : Fin k → X → ℝ
  weights : law a
  prob : ∀ i, law (q i)
  good : ∀ i, P (q i)
  bound : ∀ x, mix a q x ≤ 8*u x

theorem extract (hu : law u) (yes : rich u (1/8) P) : Nonempty (Ensemble u P) := by
  obtain ⟨_,⟨k,a,q,nn,lawful,good,rfl⟩,le,low⟩ := pack hu yes
  rw [mix_total lawful] at low
  let M := ∑ i, a i
  have pos : 0 < M := lt_of_lt_of_le (by norm_num) low
  let b := fun i => a i / M
  have hb : law b := by
    refine ⟨fun i => div_nonneg (nn i) pos.le,?_⟩
    unfold b
    rw [←Finset.sum_div]
    exact div_self pos.ne'
  refine ⟨⟨k,b,q,hb,lawful,good,fun x => ?_⟩⟩
  have eq : mix b q x = mix a q x / M := by
    unfold mix b
    simp only [div_mul_eq_mul_div,Finset.sum_div]
  rw [eq,div_le_iff₀ pos]
  refine (le x).trans ?_
  change 1/8 ≤ M at low
  linarith only [mul_le_mul_of_nonneg_left low (hu.1 x)]

theorem Ensemble.law_mix (e : Ensemble u P) : law (mix e.a e.q) :=
  ⟨fun x => Finset.sum_nonneg fun i _ => mul_nonneg (e.weights.1 i) ((e.prob i).1 x),
    (mix_total e.prob e.a).trans e.weights.2⟩

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ}  {D η ε τ : ℝ}

theorem realize (hp : p.Positive) {P : ℕ → Property A} {l : ℕ}
    (next : ∀ j, advances (P j) (P (j+1)) l) {q : Word A n → ℝ}
    (hq : law q) (ok : P 0 n q) :
    ∃ b : ℕ → ℕ, ∃ C : ℕ, 2 ≤ C ∧
      (∀ j, 0 < b j ∧ b j ≤ C^(j+1)) ∧
      ∀ j, Nonempty (Ensemble (mass p) (P (j+1) (b j))) := by
  obtain ⟨b,C,big,le,yes⟩ := iterate p hp next hq ok
  exact ⟨b,C,big,le,fun j => extract (mass_law p (b j)) (yes j)⟩

end Offer
end CutOverlaps.Dictionary.MetricCode
end
