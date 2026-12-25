import CutOverlaps.RotationPorosity

/-! Conditional means on a finite report. Null atoms receive value zero. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

def forecast (C : Cells Ω) (g : Ω → ℝ) (x : Ω) := Step.mean μ (C.atPoint x) g

omit [IsFiniteMeasure μ] in
theorem known (C : Cells Ω) (g : Ω → ℝ) : C.Known (forecast μ C g) :=
  fun _ _ same => congrArg (fun U => Step.mean μ U g) (C.stable same)

theorem weighted (H : Set Ω) (g : Ω → ℝ) :
    μ.real H * Step.mean μ H g = ∫ y in H, g y ∂μ := by
  by_cases h : μ.real H = 0
  · rw [h,zero_mul,setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top μ H)).mp h)]
  exact mul_div_cancel₀ _ h

theorem range (C : Cells Ω) (it : Integrable g μ) (hg : ∀ y, g y ∈ Icc 0 1) (x : Ω) :
    forecast μ C g x ∈ Icc 0 1 := by
  let U := C.atPoint x
  rcases (measureReal_nonneg (μ:=μ) (s:=U)).eq_or_lt with zero|live
  · change Step.mean μ U g ∈ Icc 0 1
    simp only [Step.mean,←zero,div_zero]
    exact ⟨le_rfl,zero_le_one⟩
  refine ⟨div_nonneg (integral_nonneg fun y => (hg y).1) live.le,(div_le_iff₀ live).mpr ?_⟩
  have high := integral_mono (μ:=μ.restrict U) it.integrableOn (integrable_const (1:ℝ))
    (show g ≤ fun _ => 1 from fun y => (hg y).2)
  rw [setIntegral_const,smul_eq_mul,mul_one] at high
  rwa [one_mul]

omit [IsFiniteMeasure μ] in
theorem mean_forecast (mh : MeasurableSet H) (mb : B ∈ C.parts) (sub : H ⊆ B)
    (g : Ω → ℝ) :
    (∫ y in H, forecast μ C g y ∂μ) = μ.real H * Step.mean μ B g := by
  have eq : Set.EqOn (forecast μ C g) (fun _ => Step.mean μ B g) H :=
    fun _ hy => congrArg (fun U => Step.mean μ U g) (C.eq_of_mem mb (sub hy))
  rw [setIntegral_congr_fun mh eq,setIntegral_const,smul_eq_mul]

end Forecast
end CutOverlaps.Dictionary.MetricCode
end

/-! The unnormalized information excess decomposes by coarse row
and telescopes exactly on any nested chain of reports. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

def price (F C : Cells Ω) (H : Set Ω) :=
  (∫ y in H, score μ univ F C y ∂μ) - entropy μ H F C

theorem price_nn (F C : Cells Ω) (mh : MeasurableSet H) : 0 ≤ price μ F C H :=
  sub_nonneg.mpr (predict μ mh MeasurableSet.univ (subset_univ H) F (fun _ => Subset.rfl))

theorem price_sum (F C : Cells Ω) (mh : MeasurableSet H) :
    price μ F C H = ∑ B ∈ C.parts, Step.divergence μ F (H ∩ B) B := by
  rw [price,entropy,C.integral_sum μ mh (score_integrable μ univ F C),
    C.integral_sum μ mh (score_integrable μ H F C),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B hb => ?_
  unfold Step.divergence entropy
  congr 1
  · refine setIntegral_congr_fun (mh.inter (C.part_meas hb)) fun y hy => ?_
    simp only [score,pointCost,univ_inter,blank_at,inter_univ,pair,C.eq_of_mem hb hy.2]
  refine setIntegral_congr_fun (mh.inter (C.part_meas hb)) fun y hy => ?_
  simp only [score,pointCost,univ_inter,blank_at,inter_univ,pair,C.eq_of_mem hb hy.2,inter_assoc]

omit [IsFiniteMeasure μ] in
theorem score_add (D : Set Ω) (fr : F.refines R) (rc : R.refines C) (x : Ω) :
    score μ D F C x = score μ D F R x + score μ D R C x := by
  simp only [score,pointCost,pair,inter_eq_self_of_subset_right (fr x),
    inter_eq_self_of_subset_right (rc x),inter_eq_self_of_subset_right ((fr x).trans (rc x))]
  ring

theorem price_add (H : Set Ω) (fr : F.refines R) (rc : R.refines C) :
    price μ F C H = price μ F R H + price μ R C H := by
  simp only [price,entropy,score_add μ _ fr rc]
  rw [integral_add (score_integrable μ univ F R).integrableOn
    (score_integrable μ univ R C).integrableOn,integral_add (score_integrable μ H F R).integrableOn
    (score_integrable μ H R C).integrableOn]
  ring

end Forecast
end CutOverlaps.Dictionary.MetricCode
end

/-! An averaged tilt gives a uniform estimate for all unit-range
statistics of the fine grid, on one specified conditioning event. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

theorem tilt_row (mh : MeasurableSet H) (hb : B ∈ C.parts)
    (fk : F.Known g) (hg : ∀ x, g x ∈ Icc 0 1) (pt : |t| ≤ 1/2) :
    t * ((∫ y in H ∩ B, g y ∂μ) - ∫ y in H ∩ B, forecast μ C g y ∂μ) -
      μ.real (H ∩ B) * (2*t^2) ≤ Step.divergence μ F (H ∩ B) B * Real.log 2 := by
  have mb := C.part_meas hb
  have m := mh.inter mb
  rw [mean_forecast μ m hb inter_subset_right,←weighted μ (H ∩ B) g]
  rcases (measureReal_nonneg (μ:=μ) (s:=H ∩ B)).eq_or_lt with dead|live
  · simp only [←dead,zero_mul,sub_zero,mul_zero]
    exact mul_nonneg (divergence_nonneg μ mb m inter_subset_right F) log_two_pos.le
  exact le_trans (le_of_eq (by ring)) (Step.tilt μ mb m inter_subset_right live fk hg pt)

theorem tilt_cost (mh : MeasurableSet H)
    (fk : F.Known g) (hg : ∀ x, g x ∈ Icc 0 1) (pt : |t| ≤ 1/2) :
    μ.real H * (t*(Step.mean μ H g - Step.mean μ H (forecast μ C g)) - 2*t^2) ≤
      price μ F C H * Real.log 2 := by
  have a := Finset.sum_le_sum (s:=C.parts) (fun _ hb => tilt_row μ mh hb fk hg pt)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_mul,
    ←Finset.sum_mul,←price_sum μ _ _ mh,C.mass_sum μ mh,
    ←C.integral_sum μ mh (fk.integrable μ),
    ←C.integral_sum μ mh ((known μ C g).integrable μ),
    ←weighted μ H g,←weighted μ H (forecast μ C g)] at a
  exact le_trans (le_of_eq (by ring)) a

def threshold (ε : ℝ) := (ε^2/8) / Real.log 2

theorem threshold_pos (pe : 0 < ε) : 0 < threshold ε := div_pos (by positivity) log_two_pos

theorem accuracy (mh : MeasurableSet H) (live : 0 < μ.real H)
    (pe : 0 < ε) (small : ε ≤ 1)
    (cheap : price μ F C H ≤ μ.real H * threshold ε)
    (fk : F.Known g) (hg : ∀ x, g x ∈ Icc 0 1) :
    |Step.mean μ H g - Step.mean μ H (forecast μ C g)| ≤ ε := by
  have b := mul_le_mul_of_nonneg_right cheap log_two_pos.le
  rw [threshold,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne'] at b
  have a (t : ℝ) (pt : |t| ≤ 1/2) :=
    le_of_mul_le_mul_left ((tilt_cost μ mh fk hg pt).trans b) live
  have lo := a (-(ε/4)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hi := a (ε/4) (abs_le.mpr ⟨by linarith,by linarith⟩)
  refine abs_le.mpr ⟨le_of_mul_le_mul_left ?_ pe,le_of_mul_le_mul_left ?_ pe⟩ <;>
    linarith only [lo,hi]

end Forecast
end CutOverlaps.Dictionary.MetricCode
end

/-! On an event known at an earlier stage, the integrated entropy
decrease can only grow under a further refinement. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

def fixed (R : Cells Ω) (H : Set Ω) :=
  ∀ x ∈ H, R.atPoint x ⊆ H

theorem fixed.meas (h : fixed R H) : MeasurableSet H := Angles.cells_measurable R h

theorem fixed.mono (h : fixed R H) (r : C.refines R) : fixed C H :=
  fun x hx => (r x).trans (h x hx)

theorem fixed.compl (h : fixed R H) : fixed R Hᶜ := by
  intro x hx y hy hit
  have rev : x ∈ R.atPoint y := by rw [R.stable hy]; exact R.mem x
  exact hx (h y hit rev)

theorem fixed.union (h : fixed R H) (b : fixed R B) : fixed R (H ∪ B) := by
  rintro x (hx|hx) y hy
  · exact Or.inl (h _ hx hy)
  exact Or.inr (b _ hx hy)

theorem fixed.inter (h : fixed R H) (b : fixed R B) : fixed R (H ∩ B) :=
  fun _ hx _ hy => ⟨h _ hx.1 hy,b _ hx.2 hy⟩

def bill (F C R : Cells Ω) (x : Ω) := score μ univ F C x - score μ univ F R x

theorem bill_it (F C R : Cells Ω) : Integrable (bill μ F C R) μ :=
  (score_integrable μ _ _ _).sub (score_integrable μ _ _ _)

omit [IsFiniteMeasure μ] in
theorem local_score (F : Cells Ω) (h : fixed R H) {x : Ω} (hx : x ∈ H) :
    score μ univ F R x = score μ H F R x := by
  simp only [score,pointCost,pair,univ_inter,←inter_assoc,inter_eq_self_of_subset_right (h x hx)]

theorem bill_eq (F C : Cells Ω) (h : fixed R H) :
    (∫ y in H, bill μ F C R y ∂μ) =
      (∫ y in H, score μ univ F C y ∂μ) - entropy μ H F R := by
  unfold bill
  rw [integral_sub (score_integrable μ _ _ _).integrableOn
    (score_integrable μ _ _ _).integrableOn]
  exact congrArg (_ - ·) (setIntegral_congr_fun h.meas fun _ hx => local_score μ F h hx)

theorem bill_mono {S : Cells Ω} (F C : Cells Ω) (h : fixed R H)
    (ref : S.refines R) :
    (∫ y in H, bill μ F C R y ∂μ) ≤ ∫ y in H, bill μ F C S y ∂μ := by
  rw [bill_eq μ F C h,bill_eq μ F C (h.mono ref)]
  exact sub_le_sub_left (entropy_mono μ h.meas F ref) _

theorem bill_nn (F : Cells Ω) (h : fixed R H) (ref : R.refines C) :
    0 ≤ ∫ y in H, bill μ F C R y ∂μ := by
  rw [bill_eq μ F C h]
  exact sub_nonneg.mpr (predict μ h.meas MeasurableSet.univ (subset_univ H) F ref)

theorem bill_atom (F : Cells Ω) (ref : R.refines C) (hb : B ∈ R.parts) :
    (∫ y in B, bill μ F C R y ∂μ) = price μ F C B := by
  have h : fixed R B := fun _ hy => (R.eq_of_mem hb hy).le
  rw [bill_eq μ F C h,price,entropy,entropy]
  congr 1
  refine setIntegral_congr_fun h.meas fun x hx => ?_
  have sub : B ⊆ C.atPoint x := (R.eq_of_mem hb hx) ▸ ref x
  simp only [score,pointCost,pair,←inter_assoc,inter_eq_self_of_subset_left sub,
    R.eq_of_mem hb hx,inter_self]

end Forecast
end CutOverlaps.Dictionary.MetricCode
end

/-! Stop at the first atom whose finite-alphabet prediction cost
exceeds the tolerance. Disjointness removes any factor for the
number of history lengths. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

def affordable (F C R : Cells Ω) (t : ℝ) (x : Ω) :=
  0 < μ.real (R.atPoint x) ∧ price μ F C (R.atPoint x) ≤ μ.real (R.atPoint x) * t

theorem first_charge (hr : R.refines C) (h : fixed R H)
    (bad : ∀ x ∈ H, ¬ affordable μ F C R t x) :
    μ.real H * t ≤ ∫ y in H, bill μ F C R y ∂μ := by
  rw [←R.mass_sum μ h.meas,Finset.sum_mul,R.integral_sum μ h.meas (bill_it μ F C R)]
  refine Finset.sum_le_sum fun B hb => ?_
  rcases (H ∩ B).eq_empty_or_nonempty with miss | ⟨x,hx⟩
  · rw [miss,measureReal_empty,zero_mul,setIntegral_empty]
  have eq := R.eq_of_mem hb hx.2
  have sub : B ⊆ H := by rw [←eq]; exact h x hx.1
  rw [inter_eq_self_of_subset_right sub,bill_atom μ F hr hb]
  rcases (measureReal_nonneg (μ:=μ) (s:=B)).eq_or_lt with dead | live
  · rw [←dead,zero_mul]
    exact price_nn μ F C (R.part_meas hb)
  exact le_of_not_ge fun cheap => bad x hx.1 (by unfold affordable; rw [eq]; exact ⟨live,cheap⟩)

theorem add_stage (hr : R.refines C) (h : fixed R H)
    (paid : μ.real H * t ≤ ∫ y in H, bill μ F C R y ∂μ) :
    ∃ G, H ⊆ G ∧ fixed R G ∧ (μ.real G * t ≤ ∫ y in G, bill μ F C R y ∂μ) ∧
      ∀ x ∉ G, affordable μ F C R t x := by
  let N := {x | ¬ affordable μ F C R t x}
  have n : fixed R N := by
    intro x hx y hy
    simpa only [N,Set.mem_setOf_eq,affordable,R.stable hy] using hx
  let B := Hᶜ ∩ N
  have b : fixed R B := h.compl.inter n
  have dis : Disjoint H B := disjoint_left.mpr fun _ a e => e.1 a
  refine ⟨H ∪ B,subset_union_left,h.union b,?_,?_⟩
  · have it := bill_it μ F C R
    rw [measureReal_union dis b.meas,add_mul,setIntegral_union dis b.meas it.integrableOn it.integrableOn]
    exact add_le_add paid (first_charge μ hr b fun _ hy => hy.2)
  exact fun _ hx => not_not.mp fun hy => hx (Or.inr ⟨fun a => hx (Or.inl a),hy⟩)

end Forecast
end CutOverlaps.Dictionary.MetricCode
end

/-! A maximal inequality for the information in an increasing family
of finite reports, uniform over every initial segment. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

theorem stopped (F C : Cells Ω) (P : ℕ → Cells Ω) (t : ℝ)
    (base : C = P 0) (inc : ∀ i j, i ≤ j → (P j).refines (P i)) (N : ℕ) :
    ∃ G, fixed (P N) G ∧ (μ.real G * t ≤ ∫ y in G, bill μ F C (P N) y ∂μ) ∧
      ∀ x ∉ G, ∀ i ≤ N, affordable μ F C (P i) t x := by
  have ref (i : ℕ) : (P i).refines C := by rw [base]; exact inc 0 i (Nat.zero_le i)
  induction N with
  | zero =>
    have h : fixed (P 0) ∅ := fun _ hx => hx.elim
    obtain ⟨G,_,g,pay,fit⟩ := add_stage μ (t:=t) (F:=F) (ref 0) h
      (by rw [measureReal_empty,zero_mul,setIntegral_empty])
    refine ⟨G,g,pay,?_⟩
    intro x hx i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact fit x hx
  | succ n ih =>
    obtain ⟨H,h,paid,all⟩ := ih
    have step := inc n (n+1) (Nat.le_succ _)
    obtain ⟨G,sub,g,pay,fit⟩ := add_stage μ (ref (n+1)) (h.mono step)
      (paid.trans (bill_mono μ F C h step))
    refine ⟨G,g,pay,?_⟩
    intro x hx i hi
    rcases hi.eq_or_lt with rfl|lt
    · exact fit x hx
    exact all x (fun a => hx (sub a)) i (by omega)

theorem maximal (F C : Cells Ω) (P : ℕ → Cells Ω) (base : C = P 0)
    (inc : ∀ i j, i ≤ j → (P j).refines (P i))
    {γ : ℝ} (pt : 0 < t) (N : ℕ)
    (gap : entropy μ univ F C - entropy μ univ F (P N) ≤ γ*t) :
    ∃ G, MeasurableSet G ∧ μ.real G ≤ γ ∧
      ∀ x ∉ G, ∀ i ≤ N, affordable μ F C (P i) t x := by
  obtain ⟨G,g,pay,fit⟩ := stopped μ F C P t base inc N
  refine ⟨G,g.meas,le_of_mul_le_mul_right (pay.trans (le_trans ?_ gap)) pt,fit⟩
  have total := bill_eq μ F C (R:=P N) (H:=Set.univ) (fun _ _ => subset_univ _)
  have ref : (P N).refines C := by rw [base]; exact inc 0 N (Nat.zero_le _)
  have rest := bill_nn μ F g.compl ref
  rw [setIntegral_univ,←integral_add_compl g.meas (bill_it μ F C (P N))] at total
  exact (le_add_of_nonneg_right rest).trans_eq total

end Forecast
end CutOverlaps.Dictionary.MetricCode
end

/-! The discrete conditional entropy has a lower bound. Stop sufficiently
far along any nested filtration, then a single exceptional event works
for every subsequent report at once. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

theorem simultaneous (F C : Cells Ω) (P : ℕ → Cells Ω) (base : C = P 0)
    (inc : ∀ i j, i ≤ j → (P j).refines (P i))
    {γ : ℝ} (pt : 0 < t) (pg : 0 < γ)
    (gap : ∀ N, entropy μ univ F C - entropy μ univ F (P N) ≤ γ*t) :
    ∃ G, MeasurableSet G ∧ μ.real G ≤ γ ∧
      ∀ x ∉ G, ∀ i, affordable μ F C (P i) t x := by
  let bad (N : ℕ) := {x | ∃ i ≤ N, ¬ affordable μ F C (P i) t x}
  have mb (N) : MeasurableSet (bad N) := by
    apply Angles.cells_measurable (P N)
    rintro x ⟨i,hi,miss⟩ y hy
    exact ⟨i,hi,by simpa only [affordable,(P i).stable (inc i N hi x hy)] using miss⟩
  have mono : Monotone bad := by
    rintro i j hij x ⟨n,hn,b⟩
    exact ⟨n,hn.trans hij,b⟩
  refine ⟨⋃ N, bad N,MeasurableSet.iUnion mb,?_,?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff pg.le).mp
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mono.measure_iUnion]
    apply iSup_le
    intro N
    obtain ⟨G,_,cheap,good⟩ := maximal μ F C P base inc pt N (gap N)
    have sub : bad N ⊆ G := by
      rintro x ⟨i,hi,miss⟩
      exact by_contra fun hx => miss (good x hx i hi)
    have b := ENNReal.ofReal_le_ofReal ((measureReal_mono (μ:=μ) sub).trans cheap)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at b
  intro x hx i
  exact not_not.mp fun miss => hx (mem_iUnion.mpr ⟨i,i,le_rfl,miss⟩)

theorem terminal (F : Cells Ω) (P : ℕ → Cells Ω)
    (inc : ∀ i j, i ≤ j → (P j).refines (P i))
    {γ : ℝ} (pt : 0 < t) (pg : 0 < γ) :
    ∃ L : ℕ, ∃ G, MeasurableSet G ∧ μ.real G ≤ γ ∧
      ∀ x ∉ G, ∀ n ≥ L, affordable μ F (P L) (P n) t x := by
  let d := fun i => entropy μ Set.univ F (P i)
  have bounded : BddBelow (Set.range d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact entropy_nonneg μ MeasurableSet.univ F (P i)
  obtain ⟨L,close⟩ := exists_lt_of_ciInf_lt
    (show (⨅ i, d i) < (⨅ i, d i) + γ*t from lt_add_of_pos_right _ (mul_pos pg pt))
  have gap (N : ℕ) : d L - d (L+N) ≤ γ*t := by
    linarith only [close,ciInf_le bounded (L+N)]
  obtain ⟨G,mg,cheap,good⟩ := simultaneous μ F (P L) (fun n => P (L+n)) rfl
    (fun i j le => inc _ _ (Nat.add_le_add_left le L)) pt pg gap
  refine ⟨L,G,mg,cheap,?_⟩
  intro x hx n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact good x hx i

end Forecast
end CutOverlaps.Dictionary.MetricCode
end

/-! All unit-range statistics of a finite report have the same finite
suffix approximation, on a single retained event, uniformly over every
longer past. This argument does not require any tail mixing estimate. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Forecast
open Step
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F C R : Cells Ω} {g : Ω → ℝ} {D H B : Set Ω} {t ε : ℝ}

omit [IsFiniteMeasure μ] in
theorem mean_cond (H : Set Ω) (g : Ω → ℝ) :
    Step.mean μ H g = ∫ x, g x ∂ProbabilityTheory.cond μ H := by
  rw [Step.mean,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl

def regular (F C R : Cells Ω) (ε : ℝ) (x : Ω) :=
  0 < μ.real (R.atPoint x) ∧ ∀ g : Ω → ℝ, F.Known g → (∀ y, g y ∈ Icc 0 1) →
    |Step.mean μ (R.atPoint x) g - Step.mean μ (C.atPoint x) g| ≤ ε

theorem regular_of_price (ref : R.refines C)
    (pe : 0 < ε) (small : ε ≤ 1) {x : Ω}
    (a : affordable μ F C R (threshold ε) x) : regular μ F C R ε x := by
  refine ⟨a.1,fun g fk hg => ?_⟩
  have h := accuracy μ (R.meas x) a.1 pe small a.2 fk hg
  have eq : Step.mean μ (R.atPoint x) (forecast μ C g) = Step.mean μ (C.atPoint x) g := by
    apply mul_left_cancel₀ a.1.ne'
    rw [weighted]
    exact mean_forecast μ (R.meas x) (C.finite.mem_toFinset.mpr (mem_range_self x)) (ref x) g
  rwa [eq] at h

theorem posterior (F : Cells Ω) (P : ℕ → Cells Ω)
    (inc : ∀ i j, i ≤ j → (P j).refines (P i))
    {γ : ℝ} (pe : 0 < ε) (small : ε ≤ 1) (pg : 0 < γ) :
    ∃ L : ℕ, ∃ G, MeasurableSet G ∧ μ.real G ≤ γ ∧
      ∀ x ∉ G, ∀ n ≥ L, regular μ F (P L) (P n) ε x := by
  obtain ⟨L,G,mg,cheap,fit⟩ := terminal μ F P inc (threshold_pos pe) pg
  exact ⟨L,G,mg,cheap,fun x hx n hn => regular_of_price μ (inc _ _ hn) pe small (fit x hx n hn)⟩

end Forecast
end CutOverlaps.Dictionary.MetricCode
end
