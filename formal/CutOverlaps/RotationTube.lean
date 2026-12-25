import CutOverlaps.RotationExcision
import CutOverlaps.RotationPrefix

/-! At each stopping depth the translation of the stopping prefix
approximates the true point. Project this translation, so the fine
label is known before looking past the stopping prefix. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}

def value (c : A → Space K) (u : Mode K) (j : ℕ) (x : Path A) :=
  Packet.view u (Natural.B s c (PrefixReport.length r j x) x)

theorem close (u : Mode K) (j : ℕ) (x : Path A) :
    dist (Past.observed r norm u x) (value r c u j x) ≤ 2*period j :=
  (view_dist u _ _).trans (mul_le_mul_of_nonneg_left
    (Probe.radius r norm (hit r j x).1) (by norm_num))

include norm in
theorem bounded (u : Mode K) (j : ℕ) (x : Path A) : ‖value r c u j x‖ ≤ 2 := by
  let a := Natural.B s c (PrefixReport.length r j x) x
  have h := view_dist u a 0
  rw [view_zero,dist_zero_right,dist_zero_right] at h
  exact h.trans (mul_le_of_le_one_right (by norm_num) (Layout.unit s c norm _ _))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem nested (le : j ≤ k) : (PrefixReport.report (A:=A) r k).refines (PrefixReport.report r j) := by
  intro x y hy
  have hl : PrefixReport.length r j x ≤ PrefixReport.length r k x := by
    by_contra! bad
    exact (hit r j x).2 _ bad |>.not_ge ((Nat.cast_le.mpr le).trans (hit r k x).1)
  change block 0 _ y = block 0 _ x at hy ⊢
  funext i
  exact congrFun hy ⟨i.val,i.isLt.trans_le hl⟩

theorem stable (u : Mode K) (h : y ∈ (PrefixReport.report r j).atPoint x) :
    value r c u j y = value r c u j x := by
  have e := cross_eq (hit r j y) (cross_stable (hit r j x) h)
  unfold value
  rw [e,Natural.same_translation (s:=s) (c:=c)
    (show block 0 (PrefixReport.length r j x) y = block 0 _ x from h)]

theorem measurable_value (u : Mode K) (j : ℕ) : Measurable (value r c u j) := by
  intro B _
  apply Angles.cells_measurable (PrefixReport.report r j)
  intro x hx y hy
  exact show value r c u j y ∈ B from (stable (c:=c) r u hy).symm ▸
    (show value r c u j x ∈ B from hx)

def coarse (u : Mode K) (j : ℕ) :=
  Past.reading (value r c u j) j (measurable_value r u j) (bounded r norm u j)

theorem read (u : Mode K) (j : ℕ) :
    (PrefixReport.report r j).refines (coarse r norm u j) := by
  intro x y hy
  exact congrArg ((Natural.grid K).cell j) (stable (c:=c) r u hy)

end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! Local finite lists for a dyadic mesh, without centering the
ball at a point of the support. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]

theorem neighbors (X : Cells Ω) (f : Ω → Space K) (j w : ℕ) (z : Space K)
    (read : ∀ x y, y ∈ X.atPoint x ↔
      (Natural.grid K).cell j (f y) = (Natural.grid K).cell j (f x)) :
    ∃ L : Finset (Set Ω), L.card ≤ Natural.options K w ∧
      ∀ x, (2:ℝ)^j * dist z (f x) ≤ w → X.atPoint x ∈ L := by
  let grid := (Natural.grid K).cell j
  let U (e : K → Fin (2*w+1)) := {x : Ω |
    grid (f x) = fun i => grid z i + ((e i).val:ℤ) - (w:ℤ)}
  refine ⟨Finset.univ.image U,Finset.card_image_le.trans ?_,?_⟩
  · simp [Natural.options]
  intro x h
  have a (i) : grid z i ≤ grid (f x) i + (w:ℤ) := Natural.neighbor h i
  have b (i) : grid (f x) i ≤ grid z i + (w:ℤ) := by
    rw [dist_comm] at h
    exact Natural.neighbor h i
  let e : K → Fin (2*w+1) := fun i =>
    ⟨(grid (f x) i + (w:ℤ) - grid z i).toNat,by have := b i; omega⟩
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  have eq : grid (f x) = fun i => grid z i + ((e i).val:ℤ) - (w:ℤ) := by
    funext i
    have := a i
    dsimp only [e]
    omega
  ext y
  rw [read]
  change grid (f y) = _ ↔ grid (f y) = grid (f x)
  rw [eq]

theorem small_list (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω}
    (X : Cells Ω) {R : ℝ} (nn : 0 ≤ R) (bound : ∀ x, μ.real (E ∩ X.atPoint x) ≤ R)
    {B : Set Ω} {w : ℕ} {L : Finset (Set Ω)} (few : L.card ≤ w)
    (sub : ∀ x ∈ B, X.atPoint x ∈ L) :
    μ.real (E ∩ B) ≤ w * R := by
  let T := L ∩ X.parts
  have incl : E ∩ B ⊆ ⋃ U ∈ T, E ∩ U := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_inter.mpr
      ⟨sub x hx.2,X.finite.mem_toFinset.mpr (mem_range_self x)⟩,hx.1,X.mem x⟩
  refine (measureReal_mono incl (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le T _).trans ?_)
  have le : T.card ≤ w := (Finset.card_le_card Finset.inter_subset_left).trans few
  refine (Finset.sum_le_card_nsmul _ _ R ?_).trans ?_
  · intro U hu
    obtain ⟨x,rfl⟩ := X.represented (Finset.mem_inter.mp hu).2
    exact bound x
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) nn

end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! All constants in the comparison between true and approximate
coordinates are independent of the depth and the projection. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}

theorem scaled_close (u : Mode K) (le : j ≤ l) (x : Path A) :
    (2:ℝ)^j * dist (Past.observed r norm u x) (value r c u l x) ≤ 2 := by
  have h := mul_le_mul_of_nonneg_left ((close r norm u l x).trans
    (mul_le_mul_of_nonneg_left (show period l ≤ period j from tolerance_anti
      (Nat.cast_le.mpr le)) (by norm_num : (0:ℝ) ≤ 2))) (by positivity : 0 ≤ (2:ℝ)^j)
  linarith only [h,TestGeometry.cancel_period j]

theorem difference (u : Mode K) (le : j ≤ l) (x y : Path A) :
    |(2:ℝ)^j * dist (Past.observed r norm u x) (Past.observed r norm u y) -
      2^j * dist (value r c u l x) (value r c u l y)| ≤ 4 := by
  let f := Past.observed r norm u
  let g := value r c u l
  have a := mul_le_mul_of_nonneg_left (dist_triangle4 (f x) (g x) (g y) (f y))
    (by positivity : 0 ≤ (2:ℝ)^j)
  have b := mul_le_mul_of_nonneg_left (dist_triangle4 (g x) (f x) (f y) (g y))
    (by positivity : 0 ≤ (2:ℝ)^j)
  rw [dist_comm (g y) (f y)] at a
  rw [dist_comm (g x) (f x)] at b
  unfold f g at a b
  exact abs_le.mpr ⟨by linarith only [b,scaled_close r norm u le x,scaled_close r norm u le y],
    by linarith only [a,scaled_close r norm u le x,scaled_close r norm u le y]⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem actual_dist (u : Mode K) (le : j ≤ l) (h : y ∈ (coarse r norm u l).atPoint x) :
    (2:ℝ)^j * dist (Past.observed r norm u x) (Past.observed r norm u y) ≤ extent K + 4 := by
  have size : (2:ℝ)^l * dist (value r c u l x) (value r c u l y) ≤ extent K :=
    (Natural.grid K).small _ _ _ (Eq.symm h)
  have small := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)
    (dist_nonneg (x:=value r c u l x) (y:=value r c u l y))
  linarith only [small,size,(abs_le.mp (difference r norm u le x y)).2]

include norm in
theorem step_dist (u : Mode K) (k : ℕ)
    (h : y ∈ (PrefixReport.report r j).atPoint x) :
    (2:ℝ)^(j+k) * dist (value r c u (j+k) x) (value r c u (j+k) y) ≤ ↑(8*2^k:ℕ) := by
  have a := (abs_le.mp (difference r norm u (le_refl j) x y)).2
  rw [stable (c:=c) r u h,dist_self,mul_zero,sub_zero] at a
  have d := (abs_le.mp (difference r norm u (Nat.le_add_right j k) x y)).1
  rw [pow_add,mul_assoc,mul_left_comm]
  push_cast
  rw [mul_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [a,d]) (by positivity)

end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! The endpoint conversion and the loss from reading the previous
rough projection on a finer rough cell have dimension-only costs. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {S : Set (Path A)}

def answers (K : Type*) [Fintype K] (k : ℕ) := Natural.options K (8*2^k)

def fee (K : Type*) [Fintype K] := Natural.fee K ⌈extent K + 8⌉₊

theorem positive (K : Type*) [Fintype K] (k : ℕ) : 0 < answers K k := by
  unfold answers Natural.options
  positivity

omit [Nonempty A] in
theorem forward (u : Mode K) (j k : ℕ) :
    Lists (coarse r norm u (j+k)) (PrefixReport.report r j) (answers K k) := by
  intro x
  obtain ⟨L,few,ok⟩ := neighbors (coarse r norm u (j+k)) (value r c u (j+k)) (j+k)
    (8*2^k) (value r c u (j+k) x) (fun _ _ => Iff.rfl)
  exact ⟨L,few,fun y hy => ok y (step_dist r norm u k hy)⟩

theorem back (u : Mode K) (le : j ≤ l) (mS : MeasurableSet S) :
    entropy p.law S (coarse r norm u j) (coarse r norm u l) ≤ p.law.real S * fee K := by
  apply mesh_price p.law mS (value r c u j) j ⌈extent K + 8⌉₊ (fun _ _ => Iff.rfl)
  intro x _ y _ hy
  apply le_trans _ (Nat.le_ceil _)
  linarith only [actual_dist r norm u le hy,(abs_le.mp (difference r norm u (le_refl j) x y)).1]

theorem actual (u : Mode K) (j : ℕ) (mS : MeasurableSet S) :
    entropy p.law S (actualGrid r norm j u) (coarse r norm u j) ≤ p.law.real S * fee K := by
  apply mesh_price p.law mS (Past.observed r norm u) j ⌈extent K + 8⌉₊ (fun _ _ => Iff.rfl)
  intro x _ y _ hy
  apply le_trans _ (Nat.le_ceil _)
  linarith only [actual_dist r norm u (le_refl j) hy]

end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! A predictable lower bound, with one and the same error for
every direction at the current stopping depth. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {D δ : ℝ} {e : Path A → ℝ}

def stride (k : ℕ) := k+⌈r.hi⌉₊

def error (e : Path A → ℝ) (j : ℕ) :=
  Forecast.forecast p.law (PrefixReport.report r j) (Windows.residual r j e)

def loss (T : Finset (Axis K)) (D δ : ℝ) := Windows.charge r T D δ + fee K

include h in
theorem gain (it : Integrable e p.law) (start : Start r norm p D δ k e)
    (u : Mode K) (j : ℕ) :
    Excision.guaranteed p.law (PrefixReport.report r j) (coarse r norm u (j+stride r k))
      (slope D δ u * stride r k - loss r T D δ) (error r p e j) := by
  intro x
  let B := (PrefixReport.report r j).atPoint x
  let F := actualGrid r norm (j+stride r k) u
  let G := coarse r norm u (j+stride r k)
  let C := (readings r norm T).cell 0 j
  have mb : MeasurableSet B := (PrefixReport.report r j).meas x
  have step := local_step r norm p h it start 0 (hit r j x) u 0
  dsimp only at step
  rw [zero_history,←PrefixReport.word r (hit r j x)] at step
  have move : entropy p.law B F C ≤ entropy p.law B G (blank _) + p.law.real B * fee K := by
    have weak : C.refines (blank _) := fun _ _ _ => by rw [blank_at]; exact mem_univ _
    exact (entropy_mono p.law mb F weak).trans ((Windows.chain p.law mb F G _).trans
      ((add_le_add (actual r norm p u _ mb) le_rfl).trans_eq (add_comm _ _)))
  have pay : slope D δ u * stride r k ≤ slope D δ u * k - Windows.toll T +
      Windows.charge r T D δ := by
    have nn : 0 ≤ Natural.fee K 4 :=
      Grid.list_price_nonneg (by unfold Natural.options; positivity)
    exact (le_add_of_nonneg_right nn).trans (absorb (T:=T) (k:=k) r u)
  have weight : p.law.real B * error r p e j x =
      ∫ y in B, Windows.residual r j e y ∂p.law := Forecast.weighted p.law B _
  change p.law.real B * (slope D δ u * k - Windows.toll T) ≤
    entropy p.law B F C + _ at step
  change p.law.real B * _ ≤ entropy p.law B G (blank _)
  unfold loss
  linarith only [step,move,weight,mul_le_mul_of_nonneg_left pay (show 0 ≤ p.law.real B
    from measureReal_nonneg)]

end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! Replace finite-cell control by a ball estimate at any center in
the ambient space. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

omit [Nonempty A] in
theorem radius (u : Mode K) {H : Set (Path A)} {R : ℝ} (nn : 0 ≤ R)
    (small : ∀ x, p.law.real (H ∩ (coarse r norm u j).atPoint x) ≤ R)
    (w : ℕ) (z : Space K) :
    p.law.real (H ∩ {x | dist z (Past.observed r norm u x) ≤ w*period j}) ≤
      Natural.options K (w+2) * R := by
  obtain ⟨L,few,ok⟩ := neighbors (coarse r norm u j) (value r c u j) j
    (w+2) z (fun _ _ => Iff.rfl)
  refine small_list p.law _ nn small few ?_
  intro x hx
  apply ok x
  let h := mul_le_mul_of_nonneg_left (show dist z (Past.observed r norm u x) ≤ w*period j
    from hx) (by positivity : 0 ≤ (2:ℝ)^j)
  rw [mul_left_comm,TestGeometry.cancel_period,mul_one] at h
  apply (mul_le_mul_of_nonneg_left (dist_triangle z (Past.observed r norm u x)
    (value r c u j x)) (by positivity : 0 ≤ (2:ℝ)^j)).trans
  rw [mul_add,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add h (scaled_close r norm u le_rfl x)


end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! The stopped projected cells form a finite-entropy chain. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {D δ : ℝ} {e : Path A → ℝ}

def level (j k i : ℕ) := j + stride r k * i
def tree (j k i : ℕ) := PrefixReport.report r (level r j k i)
def labels (u : Mode K) (j k i : ℕ) := coarse r norm u (level r j k i)
def errors (e : Path A → ℝ) (j k i : ℕ) := error r p e (level r j k i)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem next (j k i : ℕ) : level r j k (i+1) = level r j k i + stride r k := by
  rw [level,level,Nat.mul_succ,Nat.add_assoc]

omit [Nonempty A] in
theorem finer (j k i : ℕ) : (tree r j k (i+1)).refines (tree r j k i) :=
  Tube.nested r (by rw [next]; omega)

omit [Nonempty A] in
theorem known (e : Path A → ℝ) (j k i : ℕ) :
    (tree r j k i).Known (errors r p e j k i) := Forecast.known p.law _ _

include h in
theorem chain (it : Integrable e p.law) (start : Start r norm p D δ k e) (u : Mode K) (j : ℕ) :
    Excision.Chain p.law (tree r j k) (labels r norm u j k) (errors r p e j k)
      (answers K (stride r k)) (slope D δ u * stride r k - loss r T D δ) (fee K) := by
  refine ⟨positive _ _,finer r j k,fun _ => read _ _ _ _,known r p e j k,?_,?_,?_⟩
  · intro i
    rw [labels,next]
    exact forward r norm u _ _
  · intro i
    rw [labels,next]
    exact gain r norm p h it start u _
  intro i S mS
  apply back r norm p u _ mS
  rw [next]
  omega

end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! The accumulated forecast is a direction-independent function
of the final stopping prefix. Its expectation is controlled uniformly
in the starting level. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {N : ℕ} {ε γ : ℝ} {e : Path A → ℝ}

omit [Nonempty A] in
theorem single (j k i : ℕ) (it : Integrable e p.law) (nn : ∀ᵐ x ∂p.law, 0 ≤ e x) :
    (∀ x, 0 ≤ errors r p e j k i x) ∧
    (∫ x, errors r p e j k i x ∂p.law) ≤ multiplicity r * (∫ x, e x ∂p.law) := by
  obtain ⟨ok,positive,low⟩ := residual_cost r p (Nat.cast_nonneg (level r j k i)) it nn
  unfold errors error
  rw [Excision.budget p.law _ ok]
  exact ⟨fun _ => div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae positive))
    measureReal_nonneg,low⟩

omit [Nonempty A] in
theorem common (j : ℕ) (pk : 0 < k) (pn : 0 < N) (pe : 0 < ε) (pg : 0 < γ)
    (it : Integrable e p.law) (nn : ∀ᵐ x ∂p.law, 0 ≤ e x)
    (cheap : (∫ x, e x ∂p.law) ≤ (γ*ε/multiplicity r)*k) :
    let G := Excision.common (errors r p e j k) N (ε*↑(stride r k*N))
    Forecast.fixed (tree r j k N) G ∧ p.law.real Gᶜ ≤ γ := by
  have kn := Excision.total_known (finer r j k) (known r p e j k) N
  have big : 0 < stride r k := pk.trans_le (Nat.le_add_right _ _)
  refine ⟨Excision.recorded kn _,Excision.retained p.law kn
    (fun i => (single r p j k i it nn).1) ?_ (by positivity)⟩
  unfold Excision.total
  rw [integral_finset_sum _ (fun i _ => (known r p e j k i).integrable _)]
  have h := mul_le_mul_of_nonneg_left cheap (mult_pos r).le
  rw [←mul_assoc,mul_div_cancel₀ _ (mult_pos r).ne'] at h
  have hl := h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show k ≤ stride r k from Nat.le_add_right _ _)) (mul_pos pg pe).le)
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
    (single r p j k i it nn).2.trans hl)).trans_eq ?_
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_mul]
  ring


end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! A single stride and a single exponential rate work at all depths
and in all directions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {N : ℕ} {ε D δ : ℝ}

def decay (K : Type*) [Fintype K] (b : ℕ) (ε : ℝ) := ε / Excision.factor (answers K b)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem large (T : Finset (Axis K)) (D δ : ℝ) (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, loss r T D δ + Excision.toll + fee K < ε*stride r k := by
  let a := loss r T D δ + Excision.toll + fee K
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (a/ε))] with k h
  rw [mul_comm]
  exact (div_lt_iff₀ pe).mp (h.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _)))

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem threshold {T : Finset (Axis K)} (u : Mode K) (pn : 0 < N)
    (pay : loss r T D δ + Excision.toll + fee K < ε*stride r k) :
    let b := stride r k
    (slope D δ u - 3*ε)*↑(b*N) + ε*↑(b*N) +
      Excision.factor (answers K b) * (decay K b ε * ↑(b*N)) <
    N * (slope D δ u * b - loss r T D δ - Excision.toll - fee K) := by
  dsimp only [decay]
  rw [←mul_assoc (Excision.factor _),mul_div_cancel₀ _ (Excision.factor_pos _).ne',
    Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_left pay (Nat.cast_pos.mpr pn)]


end Tube
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform small-ball bounds for true codings. A common, high-mass
prefix event works for every projection. The remaining exceptional
event may depend on the direction, but costs exponentially little on
each individual starting prefix. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Tube
open PrefixReport Windows
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {j l k i : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def Uniform (D δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ →
    ∃ b : ℕ, 0 < b ∧ ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 0 < N → ∀ j : ℕ,
      ∃ G : Set (Path A), Forecast.fixed (PrefixReport.report r (j+b*N)) G ∧
        p.law.real Gᶜ ≤ γ ∧ ∀ u : Mode K, ∃ E : Set (Path A),
          Forecast.fixed (PrefixReport.report r (j+b*N)) E ∧
          ∀ H ∈ (PrefixReport.report r j).parts,
            p.law.real (H ∩ G ∩ E) ≤ tolerance (a*↑(b*N)) * p.law.real H ∧
            ∀ (w : ℕ) (z : Space K), p.law.real ((H ∩ Eᶜ) ∩
              {x | dist z (Past.observed r norm u x) ≤ w*period (j+b*N)}) ≤
                Natural.options K (w+2) *
                  (tolerance ((slope D δ u - 3*ε)*↑(b*N)) * p.law.real H)

theorem uniform {D δ : ℝ} (input : Past.profile p r norm D δ) :
    Uniform r norm p D δ := by
  intro ε pe γ pg
  obtain ⟨T,h⟩ := finite_directions K
  obtain ⟨k,⟨⟨e,it,nn,avg,start⟩,pay⟩,pk⟩ :=
    (((starts r norm p input (div_pos (mul_pos pg pe) (mult_pos r))).and
      (large r T D δ pe)).and (eventually_gt_atTop 0)).exists
  refine ⟨stride r k,pk.trans_le (Nat.le_add_right _ _),decay K (stride r k) ε,
    div_pos pe (Excision.factor_pos _),fun N pn j => ?_⟩
  obtain ⟨fixed,cheap⟩ := common r p j pk pn pe pg it nn avg
  refine ⟨_,fixed,cheap,fun u => ?_⟩
  obtain ⟨E,known,each⟩ := (chain r norm p h it start u j).remove p.law (threshold r u pn pay)
  refine ⟨E,known,fun H hh => ?_⟩
  obtain ⟨rare,bound⟩ := each H (by simpa only [tree,level,Nat.mul_zero,Nat.add_zero] using hh)
  exact ⟨rare,radius r norm p u (mul_nonneg (tolerance_pos _).le measureReal_nonneg) bound⟩

theorem of_strict (hp : p.Positive)
    (gap : 1 ≤ dim r norm p → imageGap (Natural.image r norm p) s (dim r norm p)) :
    ∃ δ : ℝ, 0 < δ ∧ Uniform r norm p (dim r norm p) δ := by
  obtain ⟨δ,pos,full⟩ := profile_of_strict r norm p hp gap
  exact ⟨δ,pos,uniform r norm p full⟩


end Tube
end CutOverlaps.Dictionary.MetricCode
end
