import CutOverlaps.CompanionLengths
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! A lower bound for divergence from a finite family of disjoint test events.
The comparison costs are integrated against the reference measure while
the signal itself is integrated against the actual law. -/

noncomputable section
open MeasureTheory InformationTheory Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal
namespace Tests

variable {Ω : Type*} [MeasurableSpace Ω]

theorem tangent {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    x * t ≤ klFun x + Real.exp t := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_mul]
    exact add_nonneg (klFun_nonneg le_rfl) (Real.exp_pos _).le
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t - Real.log x)) h.le
  rw [Real.exp_sub,Real.exp_log h,div_mul_cancel₀ _ h.ne'] at a
  rw [klFun]
  linarith only [a]

variable {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem single (h : klDiv μ ν ≠ ∞) (s : Set Ω) (t : ℝ) :
    μ.real s * t ≤ (∫ x in s, klFun (μ.rnDeriv ν x).toReal ∂ν) +
      ν.real s * Real.exp t := by
  obtain ⟨ac,it⟩ := klDiv_ne_top_iff.mp h
  have ok := (integrable_klFun_rnDeriv_iff ac).mpr it
  have z := setIntegral_mono (s := s)
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν) |>.mul_const t |>.integrableOn)
    ((ok.add (integrable_const (Real.exp t))).integrableOn)
    (fun x => tangent ENNReal.toReal_nonneg t)
  change (∫ x in s, (μ.rnDeriv ν x).toReal * t ∂ν) ≤
    ∫ x in s, klFun (μ.rnDeriv ν x).toReal + Real.exp t ∂ν at z
  rwa [integral_mul_const,Measure.setIntegral_toReal_rnDeriv ac,
    integral_add ok.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at z

theorem sum {I : Type*} {s : I → Set Ω} (h : klDiv μ ν ≠ ∞) (B : Finset I)
    (meas : ∀ i ∈ B, MeasurableSet (s i)) (hd : (↑B : Set I).PairwiseDisjoint s)
    (t : I → ℝ) :
    ∑ i ∈ B, μ.real (s i) * t i ≤ (klDiv μ ν).toReal +
      ∑ i ∈ B, ν.real (s i) * Real.exp (t i) := by
  obtain ⟨ac,it⟩ := klDiv_ne_top_iff.mp h
  have ok := (integrable_klFun_rnDeriv_iff ac).mpr it
  refine (Finset.sum_le_sum fun i _ => single h (s i) (t i)).trans ?_
  rw [Finset.sum_add_distrib,←integral_biUnion_finset B meas hd (fun _ _ => ok.integrableOn),
    toReal_klDiv_eq_integral_klFun ac]
  exact add_le_add (setIntegral_le_integral ok
    (ae_of_all _ fun _ => klFun_nonneg ENNReal.toReal_nonneg)) le_rfl

end Tests
end CutOverlaps.Renewal
end

/-! Write a duplicated string as a ++ b ++ a ++ b, cutting after a.
The right fragment and the length of the left fragment already identify
both a and b. These are tests on observables, with no copying flag. -/

noncomputable section
open MeasureTheory InformationTheory Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal
namespace Tests

abbrev Bits := List Bool
abbrev Index := Bits × Bits

def right (i : Index) : Bits := i.2 ++ (i.1 ++ i.2)

theorem recover {i k : Index} (l : i.1.length = k.1.length) (e : right i = right k) : i = k := by
  have n := congrArg List.length e
  simp only [right,List.length_append] at n
  have b : i.2.length = k.2.length := by omega
  obtain ⟨d,a⟩ := List.append_inj e b
  exact Prod.ext (List.append_inj_left a l) d

def digits (n : ℕ) : Finset Bits :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

theorem digits_card (n : ℕ) : (digits n).card = 2^n := by
  rw [digits,Finset.card_image_of_injective _ List.ofFn_injective,
    Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem digits_length {a : Bits} {n : ℕ} (h : a ∈ digits n) : a.length = n := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
  exact List.length_ofFn

def row (j r : ℕ) := digits r ×ˢ digits (j-r)

theorem row_size {j r : ℕ} (h : r ≤ j) {i : Index} (e : i ∈ row j r) :
    i.1.length = r ∧ (i.1 ++ i.2).length = j := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp e
  refine ⟨digits_length a,?_⟩
  rw [List.length_append,digits_length a,digits_length b,Nat.add_sub_of_le h]

def group (j : ℕ) := (Finset.range (j+1)).biUnion (row j)

theorem group_size {j : ℕ} {i : Index} (e : i ∈ group j) :
    (i.1 ++ i.2).length = j := by
  obtain ⟨r,h,a⟩ := Finset.mem_biUnion.mp e
  exact (row_size (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)) a).2

theorem group_disjoint (n : ℕ) :
    (↑(Finset.range n) : Set ℕ).PairwiseDisjoint group := by
  intro j _ k _ h
  exact Finset.disjoint_left.mpr fun _ a b => h ((group_size a).symm.trans (group_size b))

theorem row_disjoint (j : ℕ) :
    (↑(Finset.range (j+1)) : Set ℕ).PairwiseDisjoint (row j) := by
  intro r _ s _ h
  refine Finset.disjoint_left.mpr fun _ a b => h ?_
  exact (digits_length (Finset.mem_product.mp a).1).symm.trans
    (digits_length (Finset.mem_product.mp b).1)

def batch (n : ℕ) := (Finset.range n).biUnion group

theorem decompose (n : ℕ) (f : Index → ℝ) :
    ∑ i ∈ batch n, f i =
      ∑ j ∈ Finset.range n, ∑ r ∈ Finset.range (j+1), ∑ i ∈ row j r, f i := by
  rw [batch,Finset.sum_biUnion (group_disjoint n)]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_biUnion (row_disjoint j)

end Tests
end CutOverlaps.Renewal
end

/-! Charge a rectangle labelled by the two fragments to a larger rectangle
that remembers only the past length and the future fragment. Both families
remain pairwise disjoint. -/

noncomputable section
open MeasureTheory InformationTheory Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal
namespace Tests

variable {X Y : Type*} {u : X → Bits} {v : Y → Bits}

def label (u : X → Bits) (a : Bits) := {x | u x = a}

def size (u : X → Bits) (r : ℕ) := {x | (u x).length = r}

def narrow (u : X → Bits) (v : Y → Bits) (i : Index) :=
  label u i.1 ×ˢ label v (right i)

def wide (u : X → Bits) (v : Y → Bits) (i : Index) :=
  size u i.1.length ×ˢ label v (right i)

theorem enlarge (u : X → Bits) (a : Bits) : label u a ⊆ size u a.length :=
  fun _ h => congrArg List.length h

theorem wide_disjoint (u : X → Bits) (v : Y → Bits) (s : Set Index) :
    s.PairwiseDisjoint (wide u v) := by
  intro i _ k _ h
  refine Set.disjoint_left.mpr fun z hi hk => h (recover ?_ ?_)
  · exact Eq.trans (Eq.symm hi.1) hk.1
  · exact Eq.trans (Eq.symm hi.2) hk.2

theorem narrow_disjoint (u : X → Bits) (v : Y → Bits) (s : Set Index) :
    s.PairwiseDisjoint (narrow u v) := by
  intro i hi k hk h
  exact (wide_disjoint u v s hi hk h).mono
    (prod_mono (enlarge _ _) Subset.rfl) (prod_mono (enlarge _ _) Subset.rfl)

variable [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

theorem label_meas (hu : Measurable u) (a : Bits) : MeasurableSet (label u a) :=
  hu (measurableSet_singleton a)

theorem size_meas (hu : Measurable u) (r : ℕ) : MeasurableSet (size u r) :=
  ((measurable_of_countable List.length).comp hu) (measurableSet_singleton r)

theorem wide_meas (hu : Measurable u) (hv : Measurable v) (i : Index) :
    MeasurableSet (wide u v i) :=
  (size_meas hu _).prod (label_meas hv _)

theorem narrow_meas (hu : Measurable u) (hv : Measurable v) (i : Index) :
    MeasurableSet (narrow u v i) :=
  (label_meas hu _).prod (label_meas hv _)

end Tests
end CutOverlaps.Renewal
end

/-! The test at a duplicated string is the conditional surprise of its
left fragment given its length. Enlarged rectangles pay the full
exponential budget, uniformly over all half-lengths and cut positions. -/

noncomputable section
open MeasureTheory InformationTheory Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal
namespace Tests

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {u : X → Bits} {v : Y → Bits}
    {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α] [IsProbabilityMeasure β]

def test (α : Measure X) (u : X → Bits) (a : Bits) :=
  Real.log (α.real (size u a.length) / α.real (label u a))

theorem test_nonneg (ok : ∀ a, 0 < α.real (label u a)) (a : Bits) :
    0 ≤ test α u a :=
  Real.log_nonneg ((one_le_div (ok a)).mpr (measureReal_mono (enlarge _ _)))

theorem charge (ok : ∀ a, 0 < α.real (label u a)) (β : Measure Y)
    [IsProbabilityMeasure β] (v : Y → Bits) (i : Index) :
    (α.prod β).real (narrow u v i) * Real.exp (test α u i.1) =
      (α.prod β).real (wide u v i) := by
  have h := ok i.1
  have p := h.trans_le (measureReal_mono (enlarge u i.1) (μ := α))
  rw [test,Real.exp_log (div_pos p h),narrow,wide,
    measureReal_prod_prod,measureReal_prod_prod]
  field_simp

variable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

theorem budget (hu : Measurable u) (hv : Measurable v) (ok : ∀ a, 0 < α.real (label u a))
    (β : Measure Y) [IsProbabilityMeasure β] (B : Finset Index) :
    ∑ i ∈ B, (α.prod β).real (narrow u v i) * Real.exp (test α u i.1) ≤ 1 := by
  simp_rw [charge ok β v]
  rw [←measureReal_biUnion_finset (wide_disjoint u v (↑B : Set Index))
    (fun i _ => wide_meas hu hv i)]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem upper {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    (hu : Measurable u) (hv : Measurable v) (ok : ∀ a, 0 < α.real (label u a))
    (h : klDiv ρ (α.prod β) ≠ ∞) (B : Finset Index) :
    ∑ i ∈ B, ρ.real (narrow u v i) * test α u i.1 ≤ (klDiv ρ (α.prod β)).toReal + 1 :=
  (sum h B (fun i _ => narrow_meas hu hv i) (narrow_disjoint u v _)
      (fun i => test α u i.1)).trans
    (add_le_add le_rfl (budget hu hv ok β B))

end Tests
end CutOverlaps.Renewal
end

/-! A uniform binary word of length r pays at least r log 2 against
any other full-support law on words of that length. -/

noncomputable section
open MeasureTheory InformationTheory Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal
namespace Tests

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {u : X → Bits} {v : Y → Bits}
    {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α] [IsProbabilityMeasure β]

theorem logarithm {I : Type*} (s : Finset I) (p : I → ℝ) {M : ℝ}
    (pm : 0 < M) (pp : ∀ i ∈ s, 0 < p i) (tot : ∑ i ∈ s, p i ≤ M)
    (card : 0 < (s.card : ℝ)) :
    (s.card : ℝ) * Real.log s.card ≤ ∑ i ∈ s, Real.log (M / p i) := by
  have point (i : I) (h : i ∈ s) :
      Real.log s.card + 1 - (s.card : ℝ) * p i / M ≤ Real.log (M / p i) := by
    have hpi := pp i h
    have z := Real.log_le_sub_one_of_pos (div_pos (mul_pos card hpi) pm)
    rw [Real.log_div (by positivity) pm.ne',Real.log_mul card.ne' hpi.ne'] at z
    rw [Real.log_div pm.ne' hpi.ne']
    linarith only [z]
  refine le_trans ?_ (Finset.sum_le_sum point)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_div,←Finset.mul_sum]
  have bound : (s.card : ℝ) * (∑ i ∈ s, p i) / M ≤ s.card :=
    (div_le_iff₀ pm).mpr (mul_le_mul_of_nonneg_left tot card.le)
  linarith only [bound]

variable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

theorem total (hu : Measurable u) (α : Measure X) [IsProbabilityMeasure α] (r : ℕ) :
    ∑ a ∈ digits r, α.real (label u a) ≤ α.real (size u r) := by
  have disjoint : (↑(digits r) : Set Bits).PairwiseDisjoint (label u) := by
    intro a _ b _ h
    exact Set.disjoint_left.mpr fun _ ha hb => h ((Eq.symm ha).trans hb)
  rw [←measureReal_biUnion_finset disjoint (fun a _ => label_meas hu a)]
  refine measureReal_mono (iUnion₂_subset fun a ha => ?_)
  rw [← digits_length ha]
  exact enlarge _ _

theorem cost (hu : Measurable u) (ok : ∀ a, 0 < α.real (label u a)) (r : ℕ) :
    (2:ℝ)^r * (r * Real.log 2) ≤ ∑ a ∈ digits r, test α u a := by
  have count : ((digits r).card : ℝ) = 2^r := by rw [digits_card]; push_cast; rfl
  have nc : 0 < ((digits r).card : ℝ) := by rw [count]; positivity
  obtain ⟨a,h⟩ := Finset.card_pos.mp (Nat.cast_pos.mp nc)
  have pm := (ok a).trans_le (measureReal_mono (enlarge u a) (μ := α))
  rw [digits_length h] at pm
  have b := logarithm (digits r) _ pm (fun i _ => ok i) (total hu α r) nc
  rw [count,Real.log_pow] at b
  refine b.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [test,digits_length hi]

theorem row_cost (hu : Measurable u) (ok : ∀ a, 0 < α.real (label u a))
    {j r : ℕ} (h : r ≤ j) :
    (2:ℝ)^j * (r * Real.log 2) ≤ ∑ i ∈ row j r, test α u i.1 := by
  rw [row,Finset.sum_product]
  simp only [Finset.sum_const,nsmul_eq_mul,digits_card,Nat.cast_pow,Nat.cast_ofNat]
  rw [←Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost hu ok r) (by positivity : 0 ≤ (2:ℝ)^(j-r)))
  rw [←mul_assoc ((2:ℝ)^(j-r)),←pow_add,Nat.sub_add_cancel h]

end Tests
end CutOverlaps.Renewal
end

/-! The copied half of the mixture pays on every cut from zero through j.
The other half never contributes a negative amount. -/

noncomputable section
open MeasureTheory InformationTheory Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal
namespace Tests

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {u : X → Bits} {v : Y → Bits}
    {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α] [IsProbabilityMeasure β]

def scale := Real.log 2 / (4 * Copy.m)

theorem scale_pos : 0 < scale :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) Copy.m_pos)

theorem triangular (j : ℕ) :
    (j : ℝ)^2 ≤ (∑ r ∈ Finset.range (j+1), (r : ℝ)) * 2 := by
  have h := Finset.sum_range_id_mul_two (j+1)
  rw [Nat.add_sub_cancel] at h
  have g : (∑ r ∈ Finset.range (j+1), (r : ℝ)) * 2 = ((j:ℝ)+1)*j := by
    have q := congrArg Nat.cast (α := ℕ) (β := ℝ) h
    push_cast at q
    exact q
  rw [g]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

variable {ρ : Measure (X × Y)}
    [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

def recorded (ρ : Measure (X × Y)) (u : X → Bits) (v : Y → Bits) :=
  ∀ i : Index, ρ.real (narrow u v i) = Copy.w (i.1 ++ right i) / Copy.m

theorem paid (hu : Measurable u) (ok : ∀ a, 0 < α.real (label u a))
    (law : recorded ρ u v) {j r : ℕ} (pj : 0 < j) (h : r ≤ j) :
    (2 * scale * Copy.p (2*j)) * r ≤
      ∑ i ∈ row j r, ρ.real (narrow u v i) * test α u i.1 := by
  let z := Copy.p (2*j) / 2 / (2:ℝ)^j / Copy.m
  have zp : 0 ≤ z := by
    have pm := Copy.m_pos
    have pq := Copy.p_pos (2*j)
    unfold z
    positivity
  have lo (i : Index) (hi : i ∈ row j r) : z ≤ ρ.real (narrow u v i) := by
    rw [law i,right,← List.append_assoc]
    exact div_le_div_of_nonneg_right (Copy.repeated pj _ (row_size h hi).2) Copy.m_pos.le
  calc
    _ = z * ((2:ℝ)^j * (r * Real.log 2)) := by
      unfold z scale
      have := Copy.m_pos
      field_simp
      ring
    _ ≤ z * ∑ i ∈ row j r, test α u i.1 :=
      mul_le_mul_of_nonneg_left (row_cost hu ok h) zp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (lo i hi) (test_nonneg ok _)

theorem lower (hu : Measurable u) (ok : ∀ a, 0 < α.real (label u a))
    (law : recorded ρ u v) (n : ℕ) :
    scale * (∑ j ∈ Finset.range n, (j:ℝ)^2 * Copy.p (2*j)) ≤
      ∑ i ∈ batch n, ρ.real (narrow u v i) * test α u i.1 := by
  rw [decompose,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases j.eq_zero_or_pos with h|pj
  · rw [h,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg measureReal_nonneg (test_nonneg ok _)
  have sc := scale_pos
  have pp := Copy.p_pos (2*j)
  calc
    _ ≤ scale * (((∑ r ∈ Finset.range (j+1), (r : ℝ)) * 2) * Copy.p (2*j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (triangular j) pp.le) sc.le
    _ = ∑ r ∈ Finset.range (j+1), (2 * scale * Copy.p (2*j)) * r := by
      rw [←Finset.mul_sum]
      ring
    _ ≤ _ := Finset.sum_le_sum fun r h =>
      paid hu ok law pj (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))

end Tests
end CutOverlaps.Renewal
end

/-! The information is already infinite between the actual observations.
Only two measurable readers are used. For every finite truncation the test
is supported on a finite family of measurable rectangles. -/

noncomputable section
open MeasureTheory InformationTheory Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal
namespace Tests

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {u : X → Bits} {v : Y → Bits}
    {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α] [IsProbabilityMeasure β]

variable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

theorem infinite {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    (hu : Measurable u) (hv : Measurable v) (ok : ∀ a, 0 < α.real (label u a))
    (law : recorded ρ u v) (β : Measure Y) [IsProbabilityMeasure β] :
    klDiv ρ (α.prod β) = ∞ := by
  by_contra h
  let d := (klDiv ρ (α.prod β)).toReal + 1
  obtain ⟨n,w⟩ := (Copy.quadratic.eventually (eventually_gt_atTop (d / scale))).exists
  have high := (div_lt_iff₀' scale_pos).mp w
  exact high.not_ge ((lower hu ok law n).trans (upper hu hv ok h (batch n)))

end Tests

open Tests

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

theorem infinite_information (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x : Ω → X} {y : Ω → Y} {u : X → List Bool} {v : Y → List Bool}
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) (hv : Measurable v)
    (law : ∀ a b, μ.real {ω | u (x ω) = a ∧ v (y ω) = b} = Copy.w (a ++ b) / Copy.m) :
    klDiv (μ.map (fun ω => (x ω,y ω))) ((μ.map x).prod (μ.map y)) = ∞ := by
  have hxy : Measurable (fun ω => (x ω,y ω)) := hx.prodMk hy
  letI := Measure.isProbabilityMeasure_map hx.aemeasurable (μ := μ)
  letI := Measure.isProbabilityMeasure_map hy.aemeasurable (μ := μ)
  letI := Measure.isProbabilityMeasure_map hxy.aemeasurable (μ := μ)
  have ok (a : Bits) : 0 < (μ.map x).real (label u a) := by
    rw [map_measureReal_apply hx (label_meas hu a)]
    have p : 0 < μ.real {ω | u (x ω) = a ∧ v (y ω) = []} := by
      rw [law]
      exact div_pos (Copy.w_pos _) Copy.m_pos
    exact p.trans_le (measureReal_mono fun _ h => h.1)
  refine Tests.infinite hu hv ok ?_ (μ.map y)
  intro i
  rw [map_measureReal_apply hxy (narrow_meas hu hv i)]
  exact law _ _

end CutOverlaps.Renewal
end
