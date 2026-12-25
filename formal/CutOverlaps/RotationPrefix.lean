import CutOverlaps.RotationForecast

/-! The stopping word at an integer mesh level is a genuine finite
partition. It refines every cylinder ending before that level. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
    {x y : Path A} {n j k : ℕ}

def length (j : ℕ) (x : Path A) := (cross_all r (Nat.cast_nonneg j) x).choose

theorem hit (j : ℕ) (x : Path A) : x ∈ cross s j (length r j x) :=
  (cross_all r (Nat.cast_nonneg j) x).choose_spec.2

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def report (j : ℕ) : Cells (Path A) where
  atPoint x := (words A (length r j x)).atPoint x
  mem x := (words A _).mem _
  stable := by
    intro x y h
    have e : length r j y = length r j x := cross_eq (hit r j y) (cross_stable (hit r j x) h)
    rw [e]
    exact (words A _).stable h
  meas x := (words A _).meas _
  finite := by
    let S := (sizes r j).biUnion (fun n => (words A n).parts)
    refine S.finite_toSet.subset ?_
    rintro _ ⟨x,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨length r j x,
      (cross_all r (Nat.cast_nonneg j) x).choose_spec.1,
      (words A _).finite.mem_toFinset.mpr (mem_range_self x)⟩

theorem word (a : x ∈ cross s j n) :
    (report r j).atPoint x = (words A n).atPoint x := by
  change (words A (length r j x)).atPoint x = _
  rw [cross_eq (hit r j x) a]

theorem knows (short : front s x n ≤ j) :
    (report r j).atPoint x ⊆ (words A n).atPoint x := by
  have hn : n ≤ length r j x := by
    by_contra! h
    have gap : 0 < r.lo * ((n:ℝ) - length r j x) :=
      mul_pos r.positive (sub_pos.mpr (Nat.cast_lt.mpr h))
    linarith only [short,gap,(front_bound r x h.le).1,(hit r j x).1]
  intro y hy
  change block 0 (length r j x) y = block 0 (length r j x) x at hy
  change block 0 n y = block 0 n x
  funext i
  exact congrFun hy ⟨i.val,i.isLt.trans_le hn⟩

theorem known_word (short : front s x n ≤ j) :
    Forecast.fixed (report r j) ((words A n).atPoint x) := by
  intro y hy
  rw [←(words A n).stable hy]
  exact knows r ((word_time hy le_rfl).le.trans short)

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! Allocate the prediction cost of a report to its atoms. The resulting
nonnegative observable dominates the cost of every union of those atoms. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F C R : Cells Ω) {B H : Set Ω}

def densityKL (x : Ω) := Forecast.price μ F C (R.atPoint x) / μ.real (R.atPoint x)

theorem loss_nn (x : Ω) : 0 ≤ densityKL μ F C R x :=
  div_nonneg (Forecast.price_nn μ F C (R.meas x)) measureReal_nonneg

theorem loss_it : Integrable (densityKL μ F C R) μ :=
  R.integrable μ (fun B => Forecast.price μ F C B / μ.real B)

theorem loss_atom (hb : B ∈ R.parts) :
    (∫ x in B, densityKL μ F C R x ∂μ) = Forecast.price μ F C B := by
  have eq : EqOn (densityKL μ F C R) (fun _ => Forecast.price μ F C B / μ.real B) B :=
    fun _ hx => by rw [densityKL,R.eq_of_mem hb hx]
  rw [setIntegral_congr_fun (R.part_meas hb) eq,setIntegral_const,smul_eq_mul]
  by_cases h : μ.real B = 0
  · have z := (measureReal_eq_zero_iff (measure_ne_top μ B)).mp h
    rw [h,zero_mul,Forecast.price,entropy,setIntegral_measure_zero _ z,setIntegral_measure_zero _ z,sub_zero]
  exact mul_div_cancel₀ _ h

theorem loss_union (known : Forecast.fixed R H) :
    Forecast.price μ F C H ≤ ∫ x in H, densityKL μ F C R x ∂μ := by
  have m := known.meas
  rw [Forecast.price,entropy,R.integral_sum μ m (score_integrable μ univ F C),
    R.integral_sum μ m (score_integrable μ H F C),←Finset.sum_sub_distrib,
    R.integral_sum μ m (loss_it μ F C R)]
  refine Finset.sum_le_sum fun B hb => ?_
  rcases (H ∩ B).eq_empty_or_nonempty with miss | ⟨x,hx⟩
  · simp [miss]
  have sub : B ⊆ H := by rw [←R.eq_of_mem hb hx.2]; exact known x hx.1
  rw [inter_eq_self_of_subset_right sub,loss_atom μ F C R hb,Forecast.price]
  exact sub_le_sub_left (predict μ (R.part_meas hb) m sub F
    (show C.refines C from fun _ => Subset.rfl)) _

theorem loss_sum :
    (∫ x, densityKL μ F C R x ∂μ) = ∑ B ∈ R.parts, Forecast.price μ F C B := by
  rw [←setIntegral_univ,R.integral_sum μ MeasurableSet.univ (loss_it μ F C R)]
  exact Finset.sum_congr rfl fun B hb => by rw [univ_inter,loss_atom μ F C R hb]

theorem loss_add {F R' C : Cells Ω} (fr : F.refines R') (rc : R'.refines C) :
    (∫ x, densityKL μ F C R x ∂μ) =
      (∫ x, densityKL μ F R' R x ∂μ) + ∫ x, densityKL μ R' C R x ∂μ := by
  rw [loss_sum,loss_sum,loss_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ => Forecast.price_add μ B fr rc

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! The ambient lower bound also holds after conditioning on the
first crossing itself, with precisely the previous residual charge. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)

theorem zero_history (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (n : ℕ) : Grid.history A 0 n = words A n := by
  apply Cells.ext
  intro z
  simp [Grid.history,Cells.pull,MobiusOverlaps.Cuts.shift_zero]

include h in
theorem word_price {D δ : ℝ} {e : Path A → ℝ}
    (it : Integrable e p.law) (nn : ∀ᵐ x ∂p.law, 0 ≤ e x)
    (start : Start r norm p D δ k e)
    (θ : ℝ) {B : Set (Path A)} (hb : B ∈ (report r j).parts) :
    let F := (readings r norm T).cell θ (j+(k+⌈r.hi⌉₊))
    let C := (readings r norm T).cell θ j
    Forecast.price p.law F C B ≤ Porosity.excess p.law F C D (k+⌈r.hi⌉₊)
      (fun y => Windows.residual r j e y + Windows.charge r T D δ) B := by
  obtain ⟨x,rfl⟩ := (report r j).represented hb
  let B := (report r j).atPoint x
  let F := (readings r norm T).cell θ (j+(k+⌈r.hi⌉₊))
  let C := (readings r norm T).cell θ j
  let X := actualGrid r norm (j+(k+⌈r.hi⌉₊)) (ambient K)
  have i := (residual_cost r p (Nat.cast_nonneg j) it nn).1
  have mb : MeasurableSet B := (report r j).meas x
  have step := local_step r norm p h it start 0 (hit r j x) (ambient K) θ
  dsimp only at step
  rw [zero_history,←word r (hit r j x),slope_ambient] at step
  have a := absorb (k:=k) (D:=D) (δ:=δ) r (T:=T) (ambient K)
  rw [slope_ambient] at a
  have fine : entropy p.law B X F ≤ p.law.real B * Natural.fee K 4 :=
    from_atlas r norm p h mb _ _ θ
  dsimp only
  unfold Forecast.price Porosity.excess
  rw [integral_add i.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
  linarith only [step,fine,Windows.chain p.law mb X F C,
    mul_le_mul_of_nonneg_left a (measureReal_nonneg (μ:=p.law) (s:=B))]

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! A first crossing costs sublinear information on every sufficiently
long subsequent scale interval, uniformly in the starting depth. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)

def average {I : Type*} [Fintype I] (g : Coding A I) (R : Cells (Path A))
    (θ : ℝ) (j k : ℕ) :=
  ∫ x, densityKL p.law (g.cell θ (j+k)) (g.cell θ j) R x ∂p.law

include h in
theorem vanishing {δ : ℝ} (input : Past.profile p r norm (dim r norm p) δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (j : ℕ) (θ : ℝ),
      average p (readings r norm T) (report r j) θ j k ≤ 2*ε*k := by
  let D := dim r norm p
  let C := Windows.charge r T D δ
  have pm := mult_pos r
  have hh := half_pos he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (starts r norm p input (div_pos hh pm))
  obtain ⟨L,_,pay⟩ := Frames.Pace.stretch C hh
  filter_upwards [Windows.upper r norm p h he,eventually_ge_atTop (N+⌈r.hi⌉₊),
    eventually_ge_atTop L] with k up large enough j θ
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show ⌈r.hi⌉₊ ≤ k by omega)
  rw [Nat.add_comm ⌈r.hi⌉₊ n] at *
  obtain ⟨e,it,nn,avg,good⟩ := hN n (by omega)
  obtain ⟨ok,_,le⟩ := residual_cost r p (Nat.cast_nonneg j) it nn
  let f := fun y => Windows.residual r j e y + C
  have cheap : (∫ y, f y ∂p.law) ≤ ε*((n+⌈r.hi⌉₊:ℕ):ℝ) := by
    unfold f
    rw [integral_add ok (integrable_const _),integral_const,probReal_univ,one_smul]
    have a := le.trans (mul_le_mul_of_nonneg_left avg pm.le)
    rw [←mul_assoc,mul_div_cancel₀ _ pm.ne'] at a
    have b := pay.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr enough) hh.le)
    have d := a.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right n ⌈r.hi⌉₊)) hh.le)
    linarith only [b,d]
  rw [average,loss_sum]
  have int : Integrable f p.law := ok.add (integrable_const _)
  refine le_trans (Finset.sum_le_sum ?_)
    (Porosity.excess_sum p.law _ _ (report r j) int cheap (up j θ))
  exact fun _ hb => word_price r norm p h it nn good θ hb

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! Subdivide the KL budget into equal scale intervals. The stopping
partition is held fixed across the entire telescoping sum. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast

section
variable {A I : Type*} [MeasurableSpace A] [Fintype I] (p : Process A)
    (g : Coding A I) (R : Cells (Path A)) (θ : ℝ)

theorem nested {i j : ℕ} (ij : i ≤ j) : (g.cell θ j).refines (g.cell θ i) :=
  fun _ _ hy => g.cell_iff.mpr fun a => Phase.nested ij (g.cell_iff.mp hy a)

theorem split (j b c : ℕ) :
    average p g R θ j (b+c) = average p g R θ j b + average p g R θ (j+b) c := by
  unfold average
  rw [←Nat.add_assoc,add_comm (∫ x, densityKL _ _ _ _ x ∂_)]
  exact loss_add p.law R (nested g θ (Nat.le_add_right _ _)) (nested g θ (Nat.le_add_right _ _))

theorem distribute (j b N : ℕ) :
    ∑ i ∈ Finset.range N, average p g R θ (j+b*i) b ≤ average p g R θ j (b*N) := by
  induction N with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact integral_nonneg (loss_nn _ _ _ _)
  | succ n ih =>
    rw [Nat.mul_succ,split,Finset.sum_range_succ]
    exact add_le_add ih le_rfl

theorem select {j b N : ℕ} {γ : ℝ} (live : 0 < N)
    (a : average p g R θ j (b*N) ≤ γ*N) :
    ∃ i < N, average p g R θ (j+b*i) b ≤ γ := by
  by_contra! bad
  have cheap := (distribute p g R θ j b N).trans a
  have expensive := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr live.ne')
    (fun i hi => bad i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm] at expensive
  exact expensive.not_ge cheap
end

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)

include h in
theorem cheap_scale {δ : ℝ} (input : Past.profile p r norm (dim r norm p) δ)
    {b : ℕ} (pb : 0 < b) {γ : ℝ} (pg : 0 < γ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (j : ℕ) (θ : ℝ), ∃ i < N,
      average p (readings r norm T) (report r j) θ (j+b*i) b ≤ γ := by
  have pos : 0 < (b:ℝ) := Nat.cast_pos.mpr pb
  obtain ⟨N,big⟩ := eventually_atTop.1
    (vanishing r norm p h input (div_pos pg (mul_pos (by norm_num : (0:ℝ)<2) pos)))
  let M := N+1
  have bound : N ≤ b*M := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left M pb)
  refine ⟨M,Nat.succ_pos _,fun j θ => select p _ _ _ (Nat.succ_pos _) ((big _ bound j θ).trans ?_)⟩
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! Discard a prefix if its information price or its boundary frequency
is too large. Both are paid by one nonnegative integrable function. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
    {x y : Path A} {n j k : ℕ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (p : Process A)
    {F C : Cells (Path A)} {P a γ : ℝ} {E H : Set (Path A)}

def retained (F C : Cells (Path A)) (E : Set (Path A)) (a : ℝ) (H : Set (Path A)) :=
  0 < p.law.real H ∧ Forecast.price p.law F C H ≤ p.law.real H * a ∧
    p.law.real (H ∩ E) ≤ p.law.real H * a

def failure (P : ℝ) (F C : Cells (Path A)) (E : Set (Path A)) (a : ℝ) (n : ℕ) :=
  {x | front s x n ∈ Icc P (P+r.hi) ∧ ¬ retained p F C E a ((words A n).atPoint x)}

theorem fail_stable (bad : x ∈ failure r p P F C E a n)
    (same : y ∈ (words A n).atPoint x) : y ∈ failure r p P F C E a n := by
  rw [failure,mem_setOf_eq,word_time same le_rfl,(words A n).stable same]
  exact bad

theorem fail_meas (P : ℝ) (F C : Cells (Path A)) (E : Set (Path A)) (a : ℝ) (n : ℕ) :
    MeasurableSet (failure r p P F C E a n) :=
  Angles.cells_measurable (words A n) fun _ h _ same => fail_stable r p h same

def total (F C : Cells (Path A)) (R : Cells (Path A)) (E : Set (Path A)) (y : Path A) :=
  densityKL p.law F C R y + bit E y

omit [MeasurableSingletonClass A] [Fintype A]

theorem total_nn (F C R : Cells (Path A)) (E : Set (Path A)) (y : Path A) :
    0 ≤ total p F C R E y :=
  add_nonneg (loss_nn _ _ _ _ y) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem total_it (F C R : Cells (Path A)) (me : MeasurableSet E) :
    Integrable (total p F C R E) p.law :=
  (loss_it p.law F C R).add (bit_integrable p.law me)

theorem bad_cost (R : Cells (Path A)) (me : MeasurableSet E) (fixed : Forecast.fixed R H)
    (bad : ¬ retained p F C E a H) :
    p.law.real H * a ≤ ∫ y in H, total p F C R E y ∂p.law := by
  unfold total
  rw [integral_add (loss_it p.law F C R).integrableOn (bit_integrable p.law me).integrableOn,
    bit,setIntegral_indicator me]
  simp only [Pi.one_apply]
  rw [setIntegral_const,smul_eq_mul,mul_one]
  have le := loss_union p.law F C R fixed
  have nn := (Forecast.price_nn p.law F C fixed.meas).trans le
  by_cases live : 0 < p.law.real H
  · apply le_of_not_gt
    intro small
    exact bad ⟨live,le.trans ((le_add_of_nonneg_right measureReal_nonneg).trans small.le),
      (le_add_of_nonneg_left nn).trans small.le⟩
  rw [le_antisymm (not_lt.mp live) measureReal_nonneg,zero_mul]
  exact add_nonneg nn measureReal_nonneg

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! A single exceptional set at the right endpoint controls every
admissible reverse duration. The cost is independent of the number
of symbol lengths in the test range. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
    {x y : Path A} {n j k : ℕ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (p : Process A)
    {F C : Cells (Path A)} {P a γ : ℝ} {E H : Set (Path A)}

theorem fail_cost (me : MeasurableSet E) (ready : P+r.hi ≤ j) (n : ℕ) :
    p.law.real (failure r p P F C E a n) * a ≤
      ∫ y in band r 0 P n, total p F C (report r j) E y ∂p.law := by
  let B := failure r p P F C E a n
  let f := total p F C (report r j) E
  have mB : MeasurableSet B := fail_meas _ _ _ _ _ _ _ _
  have it : Integrable f p.law := total_it p F C _ me
  have sub : B ⊆ band r 0 P n := by
    intro x hx
    simp only [Reverse.band,mem_setOf_eq,Coding.shift_zero]
    exact hx.1
  refine le_trans ?_ (setIntegral_mono_set it.integrableOn
    (ae_of_all _ (total_nn p F C _ E)) (ae_of_all _ fun _ hx => sub hx))
  change p.law.real B * a ≤ ∫ y in B, f y ∂p.law
  rw [←(words A n).mass_sum p.law mB,Finset.sum_mul,(words A n).integral_sum p.law mB it]
  refine Finset.sum_le_sum fun H hh => ?_
  rcases (B ∩ H).eq_empty_or_nonempty with miss | ⟨x,hx⟩
  · simp [miss]
  have eq := (words A n).eq_of_mem hh hx.2
  have rest : H ⊆ B := by rw [←eq]; exact fun _ hy => fail_stable r p hx.1 hy
  rw [inter_eq_self_of_subset_right rest,←eq]
  exact bad_cost p _ me (known_word r (hx.1.1.2.trans ready)) hx.1.2

def suitable (P : ℝ) (F C : Cells (Path A)) (E : Set (Path A)) (a : ℝ) (G : Set (Path A)) :=
  ∀ x ∉ G, ∀ n, rear s x n ∈ Icc P (P+r.hi) →
    retained p F C E a ((words A n).atPoint (Probe.past n x))

theorem discard (me : MeasurableSet E) (ready : P+r.hi ≤ j) (pa : 0 < a)
    (pay : multiplicity r * ((∫ y, densityKL p.law F C (report r j) y ∂p.law) +
      p.law.real E) ≤ γ*a) :
    ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧ suitable r p P F C E a G := by
  let B := failure r p P F C E a
  let G := ⋃ n ∈ sizes r P, shift (-(n:ℤ)) ⁻¹' B n
  have mB (n) : MeasurableSet (B n) := fail_meas r p P F C E a n
  have mg : MeasurableSet G := MeasurableSet.biUnion (sizes r P).countable_toSet
    fun n _ => (mB n).preimage (measurable_shift _)
  refine ⟨G,mg,?_,?_⟩
  · apply le_of_mul_le_mul_right _ pa
    let w : Reverse.Window A 0 (multiplicity r) := Reverse.window r 0 P
    have bound := overlap_error p.law w.forward w.meas
      (total_it p F C (report r j) me) (ae_of_all _ (total_nn p F C _ E))
    have b : (∫ y, total p F C (report r j) E y ∂p.law) =
        (∫ y, densityKL p.law F C (report r j) y ∂p.law) + p.law.real E :=
      (integral_add (loss_it p.law F C _) (bit_integrable p.law me)).trans (by rw [bit_mean _ me])
    rw [b] at bound
    have cost : p.law.real G ≤ ∑ n ∈ sizes r P, p.law.real (B n) := by
      refine le_trans (measureReal_biUnion_finset_le _ _) ?_
      exact Finset.sum_le_sum fun n _ => (p.shift_measure (mB n) _).le
    refine le_trans (mul_le_mul_of_nonneg_right cost pa.le) (le_trans ?_ (bound.trans pay))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ => fail_cost r p me ready n
  intro x hx n time
  have size : n ∈ sizes r P := by
    apply band_size (n:=0) (x:=Probe.past n x) r
    simp only [Reverse.band,mem_setOf_eq,Coding.shift_zero]
    exact time
  exact not_not.mp fun bad => hx (mem_iUnion₂.mpr ⟨n,size,time,bad⟩)

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! Move the coarse grid by whole intermediate meshes. Such a change
keeps all finer partitions and boundary strips exactly unchanged. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {b J Q N : ℕ} {B θ t : ℝ} {i l : Fin N}

def candidate (J b Q : ℕ) (θ : ℝ) (i : Fin N) :=
  θ + ((i.val:ℝ)*Q)*period (J+b)

theorem mesh_identity (J b : ℕ) : (2:ℝ)^b * period (J+b) = period J := by
  rw [Angles.period_add,mul_left_comm,TestGeometry.cancel_period,mul_one]

theorem separate (gap : 2*B < Q) (fit : N*Q ≤ 2^b) (lt : i < l)
    (a : Phase.near J t (candidate J b Q θ i) (B*period (J+b)))
    (c : Phase.near J t (candidate J b Q θ l) (B*period (J+b))) : False := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := c
  unfold candidate at hu hv
  obtain ⟨la,lb⟩ := abs_le.mp hu
  obtain ⟨ma,mb⟩ := abs_le.mp hv
  have p := period_pos J
  have q := period_pos (J+b)
  have step := mul_lt_mul_of_pos_right gap q
  rcases le_or_gt v u with h|h
  · have e : (i.val:ℝ) + 1 ≤ l.val := by exact_mod_cast (show i.val < l.val from lt)
    have f : (v:ℝ) ≤ u := by exact_mod_cast h
    have d := mul_le_mul_of_nonneg_right e (mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) q.le)
    linarith only [la,mb,step,d,mul_le_mul_of_nonneg_right f p.le]
  have e : (l.val:ℝ) + 1 ≤ N := by exact_mod_cast l.isLt
  have f : (u:ℝ) + 1 ≤ v := by exact_mod_cast (show u + 1 ≤ v by omega)
  have bound : (N:ℝ)*Q ≤ 2^b := by exact_mod_cast fit
  have d := mul_le_mul_of_nonneg_right e (mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) q.le)
  have nn : 0 ≤ (i.val:ℝ)*Q*period (J+b) := by positivity
  linarith only [lb,ma,step,d,nn,mesh_identity J b,mul_le_mul_of_nonneg_right f p.le,
    mul_le_mul_of_nonneg_right bound q.le]

theorem preserve {L : ℕ} (le : J+b ≤ L) {r : ℝ}
    (a : Phase.near L t (candidate J b Q θ i) r) : Phase.near L t θ r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨z,hz⟩ := a
  refine ⟨z - (i.val:ℤ)*Q*2^d,?_⟩
  unfold candidate at hz
  push_cast
  have eq : t+θ - ((z:ℝ)-i.val*Q*2^d)*period (J+b+d) =
      t+(θ+(i.val:ℝ)*Q*period (J+b)) - z*period (J+b+d) := by
    linarith only [congrArg ((i.val:ℝ)*Q * ·) (mesh_identity (J+b) d)]
  rwa [eq]

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! Choose translations backwards from fine to coarse. Every tested
level then enjoys the small boundary estimate, with one final shift. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {A I : Type*} [MeasurableSpace A] [Fintype I] (p : Process A)
    (g : Coding A I) {b J Q N : ℕ} {B θ γ : ℝ}

def edge (g : Coding A I) (B : ℝ) (J b : ℕ) (θ : ℝ) :=
  Phase.edge g.value J θ (B*period (J+b))

theorem edge_meas (B : ℝ) (J b : ℕ) (θ : ℝ) :
    MeasurableSet (edge g B J b θ) :=
  Phase.measurable_edge g.measurable _ _ _

theorem one_edge (gap : 2*B < Q) (fit : N*Q ≤ 2^b)
    (pos : 0 < N) (J : ℕ) (θ : ℝ) :
    ∃ i : Fin N, p.law.real (edge g B J b (candidate J b Q θ i)) ≤ (Fintype.card I:ℝ)/N := by
  let d := candidate (N:=N) J b Q θ
  let U (a : I) (i : Fin N) := Phase.strip (fun x => g.value x a) J (d i) (B*period (J+b))
  have count (a : I) : (∑ i : Fin N, p.law.real (U a i)) ≤ 1 := by
    have dis : Pairwise (fun i l => Disjoint (U a i) (U a l)) := by
      intro i l ne
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases lt_or_gt_of_ne ne with h|h
      · exact separate gap fit h hx hy
      exact separate gap fit h hy hx
    rw [←measureReal_iUnion_fintype dis (fun _ => Phase.measurable_strip (g.measurable a) _ _ _)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have total : (∑ i : Fin N, p.law.real (edge g B J b (d i))) ≤ Fintype.card I := by
    refine (Finset.sum_le_sum (fun i _ => measureReal_iUnion_fintype_le (μ:=p.law)
      (fun a => U a i))).trans ?_
    rw [Finset.sum_comm]
    simpa using (Finset.sum_le_sum (s:=Finset.univ) fun a _ => count a)
  by_contra! bad
  have ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  have a := Finset.sum_lt_sum_of_nonempty ne (fun i _ => bad i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr pos).ne'] at a
  exact a.not_ge total

theorem translate (gap : 2*B < Q) (fit : N*Q ≤ 2^b)
    (pos : 0 < N) (J L : ℕ) :
    ∃ θ : ℝ, ∀ i < L, p.law.real (edge g B (J+2*b*i) b θ) ≤ (Fintype.card I:ℝ)/N := by
  induction L generalizing J with
  | zero => exact ⟨0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨θ,good⟩ := ih (J+2*b)
    obtain ⟨u,cheap⟩ := one_edge p g gap fit pos J θ
    refine ⟨candidate J b Q θ u,?_⟩
    rintro (_|i) h
    · simpa only [mul_zero,add_zero] using cheap
    rw [show J+2*b*(i+1) = J+2*b+2*b*i by ring]
    refine (measureReal_mono ?_).trans (good i (by omega))
    intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨a,preserve (show J+b ≤ J+2*b+2*b*i by omega) ha⟩

theorem safety (B : ℝ) (pg : 0 < γ) :
    ∀ᶠ b : ℕ in atTop, ∀ J L : ℕ, ∃ θ : ℝ,
      ∀ i < L, p.law.real (edge g B (J+2*b*i) b θ) ≤ γ := by
  obtain ⟨Q,gap⟩ := exists_nat_gt (2*B)
  obtain ⟨N,pos,bound⟩ := Frames.Pace.stretch (Fintype.card I) pg
  filter_upwards [eventually_ge_atTop (N*Q)] with b hb J L
  obtain ⟨θ,good⟩ := translate p g gap (hb.trans (Nat.lt_two_pow_self).le) pos J L
  exact ⟨θ,fun i hi => (good i hi).trans ((div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr bound)⟩

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end

/-! Select a bounded relative depth and one translated grid. At every
retained endpoint and every admissible word, the short-scale prediction
price and the boundary frequency are simultaneously small. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PrefixReport
open Windows Reverse Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)

def approved {I : Type*} [Fintype I] (g : Coding A I) (P B a : ℝ)
    (l b : ℕ) (θ : ℝ) (G : Set (Path A)) :=
  suitable r p P (g.cell θ (l+2*b)) (g.cell θ l) (edge g B l b θ) a G

include h

theorem choose {δ : ℝ} (input : Past.profile p r norm (dim r norm p) δ)
    (B : ℝ) {a γ : ℝ} (pa : 0 < a) (pg : 0 < γ) :
    ∀ᶠ b : ℕ in atTop, ∃ N : ℕ, 0 < N ∧
      ∀ (P : ℝ) (J : ℕ), P+r.hi ≤ J →
        ∃ (θ : ℝ) (i : ℕ), i < N ∧ ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧
          approved r p (readings r norm T) P B a (J+2*b*i) b θ G := by
  let g := readings r norm T
  let τ := γ*a / multiplicity r / 2
  have pm := mult_pos r
  have pt : 0 < τ := half_pos (div_pos (mul_pos pg pa) pm)
  filter_upwards [safety p g B pt,eventually_gt_atTop 0] with b phase pb
  obtain ⟨N,pn,good⟩ := cheap_scale r norm p h input (b:=2*b) (by positivity) pt
  refine ⟨N,pn,?_⟩
  intro P J le
  obtain ⟨θ,clean⟩ := phase J N
  obtain ⟨i,hi,cheap⟩ := good J θ
  refine ⟨θ,i,hi,discard r p (edge_meas g B (J+2*b*i) b θ) le pa ?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add cheap (clean i hi)) pm.le).trans ?_
  rw [←two_mul]
  exact le_of_eq (by unfold τ; field_simp)

theorem of_strict (hp : p.Positive)
    (gap : 1 ≤ dim r norm p → imageGap (Natural.image r norm p) s (dim r norm p))
    (B : ℝ) {a γ : ℝ} (pa : 0 < a) (pg : 0 < γ) :
    ∀ᶠ b : ℕ in atTop, ∃ N : ℕ, 0 < N ∧
      ∀ (P : ℝ) (J : ℕ), P+r.hi ≤ J →
        ∃ (θ : ℝ) (i : ℕ), i < N ∧ ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧
          approved r p (readings r norm T) P B a (J+2*b*i) b θ G := by
  obtain ⟨_,_,input⟩ := profile_of_strict r norm p hp gap
  exact choose r norm p h input B pa pg

end PrefixReport
end CutOverlaps.Dictionary.MetricCode
end
