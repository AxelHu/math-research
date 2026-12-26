import CutOverlaps.JunctionExceptional

/-! Pulling back the deletion event through the stopped word.
The new center is obtained from the inverse affine map. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

theorem recentered (T : Trial A) (h : ∀ J ∈ K, S.Allows K J 0) (pc : 0 ≤ C)
    (b u B κ ε : ℝ) :
    ∀ᵐ x ∂p.μ, front S (T.N x) x ≤ u+B →
      Clean S (p.fresh (T.last x)) K b (C * Real.exp B) b κ ε →
      Clean S (T.rows p x) K (u+b) C b κ ε := by
  filter_upwards [T.reads p] with x hx l clean J hj
  let n := T.N x
  let q := chunk n x
  obtain ⟨V,v,g⟩ := h J hj q
  obtain ⟨U,mU,cU,small⟩ := clean V v
  let sh := trial_shift p T x
  refine ⟨shift n ⁻¹' U,sh.measurable mU,?_,?_⟩
  · rw [←preimage_compl,sh.measureReal_preimage mU.compl.nullMeasurableSet]
    exact cU
  intro y
  let z := (Trip.product S.f q).symm y
  have e : points S.f q z = y := by
    rw [←Trip.product_apply]; exact (Trip.product S.f _).apply_symm_apply _
  have m := mU.inter (measurableSet_le
    ((S.project_m V).dist (measurable_const (a := proj V z)))
    (measurable_const (a := C * Real.exp B * Real.exp (-b))))
  have r := small (proj V z)
  rw [←sh.measureReal_preimage m.nullMeasurableSet] at r
  refine le_trans ?_ r
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hx] with w hw e₀
  refine ⟨e₀.1,?_⟩
  apply (mul_le_mul_iff_right₀ (Trip.factor_pos S.pos q)).mp
  have fit := g (S.Y (shift n w)) z
  rw [zero_mul,add_zero,e,show q = chunk n w from hw.symm,←S.code.iterate] at fit
  rw [show chunk n w = q from hw] at fit
  refine fit.trans ((projected_bound J (S.Y w) y).trans
    ((show dist (S.project J w) y ≤ C * Real.exp (-(u+b)) from e₀.2).trans ?_))
  rw [←exp_cost,show Real.exp (-spanCost S q) * (C * Real.exp B * Real.exp (-b)) =
    C * Real.exp (-spanCost S q + B + -b) by
      simp only [Real.exp_add]; ring]
  apply mul_le_mul_of_nonneg_left _ pc
  apply Real.exp_le_exp.mpr
  change spanCost S q ≤ u+B at l
  linarith only [l]

end Flight

end CutOverlaps.History.Junction
end

/-! Uniform passage of short lists through a first crossing. The
starting threshold is free and the exceptional set is shared by every line. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

theorem clean_pass (r : Outbound p S a) (h : RegularFamily p S K κ)
    (pc : 0 ≤ C) (pe : 0 < ε) (pd : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∀ u, 0 ≤ u → ∃ F : Set (Path A), MeasurableSet F ∧
      p.μ.real F ≤ δ ∧ ∀ᵐ x ∂p.μ, x ∉ F →
        Clean S ((pass r.here u 0).rows p x) K (u+b) C b κ ε := by
  obtain ⟨B,hb⟩ := (pass_tight r 0 (half_pos pd)).exists
  obtain ⟨η,pη,g⟩ := pass_past r (half_pos pd)
  have dd := h.2 (C * Real.exp B) (mul_nonneg pc (Real.exp_pos _).le)
  filter_upwards [clean_past dd pe pη] with b hh u pu
  obtain ⟨U,mU,cU,all⟩ := hh
  let T := pass r.here u 0
  let F := {x | u+B < front S (T.N x) x}
  have m : MeasurableSet F := measurableSet_lt measurable_const
    (select_m (f := front S) T.meas (front_m S))
  refine ⟨F ∪ T.last ⁻¹' U,m.union (T.last_m mU),?_,?_⟩
  · exact (measureReal_union_le _ _).trans
      ((add_le_add (hb u pu) (g U mU cU u pu _)).trans_eq (add_halves _))
  filter_upwards [recentered (p := p) T h.1 pc b u B κ ε,T.outer _ all] with x ax bx ex
  exact ax (not_lt.mp (not_or.mp ex).1) (bx (not_or.mp ex).2)

theorem stationary_family (d : IntegrableWords p S) (w : S.stable p W)
    (l : κ < S.D p W) : RegularFamily p S {W} κ := by
  refine ⟨?_,fun _ pc => d.invariant_deletion w pc l⟩
  rintro _ rfl
  exact fits_near w (by simp)

theorem axes_family (d : IntegrableWords p S) (w : S.stable p W)
    (l : W < (S.carrier p).direction) (strict : S.StrictAt p W) (bridges : S.CommonPieces p) :
    ∃ κ, S.D p W - 1 < κ ∧ RegularFamily p S (S.Lines p W) κ := by
  obtain ⟨ρ,r,h⟩ := d.line_deletion w l strict bridges
  exact ⟨S.D p W - 1 + ρ/2,by linarith only [r],fun _ j =>
    line_allows d.carrier_stable w le_rfl j,fun _ pc => h _ _ pc (by linarith only [r])⟩

end Flight

end CutOverlaps.History.Junction
end

/-! Testing displacement by integer multiples of a vector. A
single trial with zero shift is also allowed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

def trail (S : Similarities A E) (W : Submodule ℝ E) (G : Set (Path A))
    (z : E) (t a : ℝ) (i : ℕ) :=
  {x | ∃ y ∈ G, dist (S.project W x + (i:ℝ) • z) (S.project W y) < a * Real.exp (-t)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem trail_m (S : Similarities A E) (W : Submodule ℝ E) (G : Set (Path A))
    (z : E) (t a : ℝ) (i : ℕ) :
    MeasurableSet (trail S W G z t a i) := by
  let U := ⋃ y ∈ G, ball (S.project W y) (a * Real.exp (-t))
  have e : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have h : trail S W G z t a i = (fun x => S.project W x + (i:ℝ) • z) ⁻¹' U := by
    ext x
    simp only [trail,mem_setOf_eq,mem_preimage,U,mem_iUnion,mem_ball,exists_prop]
  rw [h]
  exact (S.project_m W).add_const _ e.measurableSet

structure Slide (J : Submodule ℝ E) (c C t : ℝ) (M : ℕ) (z : E) : Prop where
  pos : 0 < c
  nn : 0 ≤ C
  fixed : proj J z = 0
  lower : M ≤ 1 ∨ c * Real.exp (-t) ≤ ‖z‖
  upper : ‖z‖ ≤ C * Real.exp (-t)

def tube (S : Similarities A E) (W : Submodule ℝ E)
    (z q : E) (t R : ℝ) (i : ℕ) :=
  {x | dist (S.project W x + (i:ℝ) • z) q ≤ R * Real.exp (-t)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem tube_m (S : Similarities A E) (W : Submodule ℝ E) (z q : E) (t R : ℝ)
    (i : ℕ) : MeasurableSet (tube S W z q t R i) :=
  measurableSet_le (((S.project_m W).add_const _).dist measurable_const) measurable_const

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] [MeasurableSpace E] in
theorem Slide.separated (s : Slide J c C t M z) (_hi : i < M) (hj : j < M) (l : i ≤ j)
    (a : E) :
    ((j:ℝ) - i) * (c * Real.exp (-t)) ≤ dist (a + (i:ℝ) • z) (a + (j:ℝ) • z) := by
  rcases s.lower with h|h
  · rw [show j = i by omega,sub_self,zero_mul]
    exact dist_nonneg
  have u : 0 ≤ (j:ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr l)
  rw [dist_comm,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_of_nonneg u]
  exact mul_le_mul_of_nonneg_left h u

end Flight

end CutOverlaps.History.Junction
end

/-! A fine target cell can only be visited a bounded number of
times along a slide, and each visit is visible from the same projection. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem Slide.count (s : Slide J c C t M z) (pr : 0 ≤ R) {F : Finset ℕ}
    (h : ∀ i ∈ F, i < M ∧ x ∈ tube S W z q t R i) :
    (F.card:ℝ) ≤ 1 + 2*R/c := by
  rcases F.eq_empty_or_nonempty with e|e
  · rw [e,Finset.card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two pr) s.pos.le)
  let i := F.min' e
  let j := F.max' e
  have hi := F.min'_mem e
  have hj := F.max'_mem e
  have le : i ≤ j := F.le_max' _ hi
  have sub : F ⊆ Finset.Icc i j :=
    fun _ h => Finset.mem_Icc.mpr ⟨F.min'_le _ h,F.le_max' _ h⟩
  have d := (s.separated (h i hi).1 (h j hj).1 le (S.project W x)).trans
    ((dist_triangle_right _ _ q).trans (add_le_add (h i hi).2 (h j hj).2))
  have l : (j:ℝ)-i ≤ 2*R/c := by
    apply (le_div_iff₀ s.pos).mpr
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (-t))).mp
    rw [mul_assoc, two_mul, add_mul]
    exact d
  have f : (F.card:ℝ) ≤ ((Finset.Icc i j).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
  rw [Nat.card_Icc,Nat.cast_sub (le.trans (Nat.le_succ _)),Nat.cast_succ] at f
  linarith only [f,l]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem Slide.visible (s : Slide J c C t M z) (l : W ≤ J) (h : x ∈ tube S W z q t R i) :
    dist (S.project J x) (proj J q) ≤ R * Real.exp (-t) := by
  have d : dist (proj J (S.project W x + (i:ℝ) • z)) (proj J q) ≤
      dist (S.project W x + (i:ℝ) • z) q := by
    rw [dist_eq_norm,←map_sub,dist_eq_norm]; exact projection_bound _ _
  rw [map_add,S.project_between l,map_smul,s.fixed,smul_zero,add_zero] at d
  exact d.trans h

end Flight

end CutOverlaps.History.Junction
end

/-! Charge all visits to a single fine cell to a single
projected ball. The deletion is made just once. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Slide.charge (s : Slide J c C t M z) (l : W ≤ J) (q : E)
    (pr : 0 ≤ R) (m : MeasurableSet U)
    (a : ∀ y, ν.real (U ∩ {x | dist (S.project J x) y ≤ R * Real.exp (-t)}) ≤
      Real.exp (-(κ*b))) :
    (∑ i ∈ Finset.range M, ν.real (U ∩ tube S W z q t R i)) ≤
      (1+2*R/c) * Real.exp (-(κ*b)) := by
  let F := fun i => U ∩ tube S W z q t R i
  let Y := U ∩ {x | dist (S.project J x) (proj J q) ≤ R * Real.exp (-t)}
  have my : MeasurableSet Y := m.inter (measurableSet_le
    ((S.project_m J).dist measurable_const) measurable_const)
  have p : 0 ≤ 1+2*R/c :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two pr) s.pos.le)
  refine le_trans (count_cost (F := F) (Finset.range M)
    (fun _ _ => m.inter (tube_m _ _ _ _ _ _ _))
    ((integrable_const (1+2*R/c)).indicator my) ?_) ?_
  · intro x
    letI : DecidablePred (fun i => x ∈ F i) := fun _ => Classical.propDecidable _
    by_cases e : x ∈ Y
    · rw [Set.indicator_of_mem e]
      exact s.count (S := S) (x := x) (W := W) (q := q) pr fun i hi =>
        ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.2⟩
    have ne (i) (_ : i ∈ Finset.range M) : x ∉ F i :=
      fun g => e ⟨g.1,s.visible l g.2⟩
    rw [Set.indicator_of_notMem e,Finset.filter_false_of_mem ne,Finset.card_empty,Nat.cast_zero]
  rw [integral_indicator my,setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (a _) p

end Flight

end CutOverlaps.History.Junction
end

/-! A rowwise counting bound for the union of a list of fine
cells translated along a line. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Slide.trail_price (s : Slide J c C t M z) (l : W ≤ J) (j : J ∈ K)
    (pr : 0 ≤ R) (ok : Clean S ν K t R b κ ε) (F : Finset (Index E))
    (cover : ∀ᵐ x ∂ν, ∀ i < M, x ∈ trail S W G z t 1 i →
      ∃ k ∈ F, x ∈ tube S W z (center t k) t R i) :
    (∑ i ∈ Finset.range M, ν.real (trail S W G z t 1 i)) ≤
      M * ε + F.card * ((1+2*R/c) * Real.exp (-(κ*b))) := by
  obtain ⟨U,mU,a,d⟩ := ok J j
  let O := fun i k => U ∩ tube S W z (center t k) t R i
  have e (i) (hi : i ∈ Finset.range M) : ν.real (trail S W G z t 1 i) ≤
      ε + ∑ k ∈ F, ν.real (O i k) := by
    have sub : ∀ᵐ x ∂ν, x ∈ trail S W G z t 1 i → x ∈ Uᶜ ∪ ⋃ k ∈ F, O i k := by
      filter_upwards [cover] with x hx y
      by_cases z : x ∈ U
      · obtain ⟨k,b,c⟩ := hx i (Finset.mem_range.mp hi) y
        exact Or.inr (mem_iUnion₂.mpr ⟨k,b,z,c⟩)
      exact Or.inl z
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans
      ((measureReal_union_le _ _).trans (add_le_add a (measureReal_biUnion_finset_le _ _)))
  refine (Finset.sum_le_sum e).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_comm]
  refine add_le_add le_rfl ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := F)
    (fun k _ => s.charge l (center t k) pr mU d)

end Flight

end CutOverlaps.History.Junction
end

/-! Only a bounded number of coarse cells can enter a stopped
row, even when translated through an entire coarse cell width. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
  [MeasurableSpace E] [BorelSpace E] in
theorem Slide.box {y₀ : E} (s : Slide J c C (u+b) M z)
    (hb : 0 ≤ b) (m : (M:ℝ) ≤ Real.exp b) (i₀ : i < M)
    (a : dist q v ≤ R * Real.exp (-u))
    (e : dist (q + (i:ℝ) • z) y₀ < 1 * Real.exp (-(u+b))) :
    key u y₀ ∈ Mesh.box (key u v) (side E (1+C+R) 0) := by
  have n : ‖(i:ℝ) • z‖ ≤ C * Real.exp (-u) := by
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg i)]
    refine (mul_le_mul ((Nat.cast_le.mpr i₀.le).trans m) s.upper
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,←Real.exp_add,show b + -(u+b) = -u by ring]
  have d : dist (q + (i:ℝ) • z) q ≤ C * Real.exp (-u) := by
    rwa [dist_eq_norm,add_sub_cancel_left]
  have l : Real.exp (-(u+b)) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by linarith only [hb])
  apply reaches
  rw [Real.exp_zero,mul_one]
  have z := (dist_triangle y₀ q v).trans (add_le_add (dist_triangle y₀ (q+(i:ℝ) • z) q) a)
  rw [dist_comm y₀ (q + (i:ℝ) • _)] at z
  linarith only [z,l,d,e]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace E]
  [BorelSpace E] in
theorem connects (a : dist q v < 1 * Real.exp (-t)) :
    dist q (center t (key t v)) ≤ (1 + Mesh.width E) * Real.exp (-t) := by
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add a.le (Mesh.close t v))

end Flight

end CutOverlaps.History.Junction
end

/-! An exponential bound on visits to the likely fine cells of
the stationary law, in an arbitrary localized conditional row. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

def likely (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (u b θ : ℝ) :=
  heavy p.μ (watch S W 0 (u+b)) (watch S W 0 u) (θ*b)

def countFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c C R : ℝ) :=
  (((2*side E (1+C+R) 0 + 1)^Module.finrank ℝ E : ℕ) : ℝ) *
    (1+2*(1+Mesh.width E)/c)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem trial_visit (p : Law A) (s : Slide J c C (u+b) M z) (l : W ≤ J) (j : J ∈ K)
    (hb : 0 ≤ b) (m : (M:ℝ) ≤ Real.exp b)
    (nesting : nest (watch S W 0 (u+b)) (watch S W 0 u))
    (localized : ∃ v, ∀ᵐ x ∂ν, dist (S.project W x) v ≤ R * Real.exp (-u))
    (ok : Clean S ν K (u+b) (1+Mesh.width E) b κ ε) (θ : ℝ) :
    (∑ i ∈ Finset.range M, ν.real (trail S W (likely p S W u b θ) z (u+b) 1 i)) ≤
      M * ε + countFactor E c C R * Real.exp ((θ-κ)*b) := by
  obtain ⟨v,hv⟩ := localized
  let P := Mesh.box (key u v) (side E (1+C+R) 0)
  obtain ⟨F,cf,lf⟩ := Forecast.slots (μ := p.μ) nesting P (θ*b)
  have pr := add_nonneg zero_le_one (width_pos E).le
  refine (s.trail_price l j pr ok F ?_).trans ?_
  · filter_upwards [hv] with x hx i hi y
    obtain ⟨a,ha,e⟩ := y
    have aP : watch S W 0 u a ∈ P := by
      change key u (S.project W a + 0) ∈ P
      rw [add_zero]
      exact s.box hb m hi hx e
    refine ⟨_,lf _ ha aP,?_⟩
    change dist (S.project W x + (i:ℝ) • z)
      (center (u+b) (key (u+b) (S.project W a + 0))) ≤ _
    rw [add_zero]
    exact connects e
  have nn : 0 ≤ 1+2*(1+Mesh.width E)/c :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two pr) s.pos.le)
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right cf
    (mul_nonneg nn (Real.exp_pos _).le)).trans_eq ?_)
  unfold countFactor P
  rw [box_size,sub_mul,sub_eq_add_neg,Real.exp_add]
  ring

end Flight

end CutOverlaps.History.Junction
end

/-! Integration of a uniform rowwise counting inequality through
a kernel. No choice of a center or a line need be measurable in the row. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {π : Measure Ω} [IsProbabilityMeasure π] {ρ : ProbabilityTheory.Kernel Ω Ω}
  [IsMarkovKernel ρ] {B : Set Ω} {C : ℝ}

theorem count_mean (mix : ρ ∘ₘ μ = π) (s : Finset I)
    {F : I → Set Ω} (m : ∀ i, MeasurableSet (F i))
    (mb : MeasurableSet B) (pc : 0 ≤ C)
    (good : ∀ᵐ x ∂μ, x ∉ B → (∑ i ∈ s, (ρ x).real (F i)) ≤ C) :
    (∑ i ∈ s, π.real (F i)) ≤ C + μ.real B * s.card := by
  let f := fun i x => (ρ x).real (F i)
  have it (i) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = π.real (F i) := by
    have a := (Report.kernel_mean mix ((integrable_const (1:ℝ)).indicator (m i))).2
    simpa only [integral_indicator (m i),setIntegral_const,smul_eq_mul,mul_one] using a
  have j := (integrable_const (μ := μ) (s.card:ℝ)).indicator mb
  have l : ∀ᵐ x ∂μ, (∑ i ∈ s, f i x) ≤ C + B.indicator (fun _ => (s.card:ℝ)) x := by
    filter_upwards [good] with x h
    by_cases e : x ∈ B
    · rw [Set.indicator_of_mem e]
      have z : (∑ i ∈ s, f i x) ≤ ∑ _ ∈ s, (1:ℝ) :=
        Finset.sum_le_sum (fun _ _ => measureReal_le_one)
      simpa using z.trans (le_add_of_nonneg_left pc)
    rw [Set.indicator_of_notMem e,add_zero]
    exact h e
  simp_rw [←fun i => (it i).2]
  rw [←integral_finset_sum s (fun i _ => (it i).1)]
  refine (integral_mono_ae (integrable_finset_sum s (fun i _ => (it i).1))
    ((integrable_const C).add j) l).trans_eq ?_
  rw [integral_add' (integrable_const _) j,integral_indicator mb,
    setIntegral_const,smul_eq_mul,integral_const,probReal_univ,one_smul]

end Flight

end CutOverlaps.History.Junction
end

/-! Transfer all slide estimates through the stopped law, with
a single error event independent of the direction and the slide. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

variable {θ : ℝ} {T : Trial A}

def ReadyRow (p : Law A) (S : Similarities A E) (K : Set (Submodule ℝ E))
    (W : Submodule ℝ E) (u b κ ε R : ℝ) (T : Trial A) (x : Path A) :=
  Clean S (T.rows p x) K (u+b) (1+Mesh.width E) b κ ε ∧
    ∃ v, ∀ᵐ y ∂T.rows p x, dist (S.project W y) v ≤ R * Real.exp (-u)

theorem prepare (r : Outbound p S a) (h : RegularFamily p S K κ)
    (bd : ∀ x, ‖S.Y x‖ ≤ R) (W : Submodule ℝ E) (pe : 0 < ε) (pd : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∀ u, 0 ≤ u → ∃ F : Set (Path A), MeasurableSet F ∧
      p.μ.real F ≤ δ ∧ ∀ᵐ x ∂p.μ, x ∉ F →
        ReadyRow p S K W u b κ ε R (pass r.here u 0) x := by
  filter_upwards [clean_pass r h (add_nonneg zero_le_one (width_pos E).le) pe pd]
    with b hb u pu
  obtain ⟨F,mf,c,f⟩ := hb u pu
  let T := pass r.here u 0
  refine ⟨F,mf,c,?_⟩
  filter_upwards [f,T.reads p] with x hx ex nf
  refine ⟨hx nf,pivot S W (chunk (T.N x) x),?_⟩
  filter_upwards [ex] with y hy
  rw [←hy]
  apply around_pivot bd
  unfold front
  rw [hy]
  exact pass_lower r.here u 0 x

theorem trial_total (mix : T.rows p ∘ₘ ν = ν)
    (mU : MeasurableSet U) (cost : ν.real U ≤ ε)
    (good : ∀ᵐ x ∂ν, x ∉ U → ReadyRow p S K W u b κ ε R T x)
    (pe : 0 < ε) (s : Slide J c C (u+b) M z) (l : W ≤ J) (j : J ∈ K)
    (hb : 0 ≤ b) (m : (M:ℝ) ≤ Real.exp b)
    (nesting : nest (watch S W 0 (u+b)) (watch S W 0 u)) (θ : ℝ) :
    (∑ i ∈ Finset.range M, ν.real (trail S W (likely p S W u b θ) z (u+b) 1 i)) ≤
      M * (2*ε) + countFactor E c C R * Real.exp ((θ-κ)*b) := by
  have h := good.mono fun _ hx nx =>
    trial_visit p s l j hb m nesting (hx nx).2 (hx nx).1 θ
  have q : 0 ≤ countFactor E c C R := by
    unfold countFactor
    have pc := s.pos
    have pw := width_pos E
    positivity
  have v := count_mean mix (Finset.range M)
    (fun i => trail_m S W _ z (u+b) 1 i) mU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) pe.le) (mul_nonneg q (Real.exp_pos _).le)) h
  rw [Finset.card_range] at v
  linarith only [v,mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) M)]

end Flight

end CutOverlaps.History.Junction
end
