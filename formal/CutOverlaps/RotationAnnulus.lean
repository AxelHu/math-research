import CutOverlaps.RatioRate
import CutOverlaps.RotationDirections

/-! A close pair pays the square root of its discrepancy from
the first later annulus at which the dyadic test fails. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus


variable {Ω : Type*} (B : ℕ → Set Ω)

def piece (i : ℕ) (x : Ω) (a : ℕ) :=
  (1/2:ℝ)^a * (B (i+a)).indicator (fun _ => (1:ℝ)) x

def weight (i : ℕ) (x : Ω) := ∑' a, piece B i x a

def segment (i d : ℕ) (x : Ω) := ∑ a ∈ Finset.range d, piece B i x a

theorem part (i : ℕ) (x : Ω) (a : ℕ) : 0 ≤ piece B i x a ∧ piece B i x a ≤ (1/2:ℝ)^a := by
  by_cases h : x ∈ B (i+a)
  · rw [piece,Set.indicator_of_mem h,mul_one]
    exact ⟨by positivity,le_rfl⟩
  rw [piece,Set.indicator_of_notMem h,mul_zero]
  exact ⟨le_rfl,by positivity⟩

theorem converges (i : ℕ) (x : Ω) : Summable (piece B i x) :=
  Summable.of_nonneg_of_le (fun a => (part B i x a).1) (fun a => (part B i x a).2)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem weight_nn (i : ℕ) (x : Ω) : 0 ≤ weight B i x :=
  tsum_nonneg fun a => (part B i x a).1

theorem half_bound (d : ℕ) : (∑ a ∈ Finset.range d, (1/2:ℝ)^a) ≤ 2 := by
  have low : 0 ≤ (1/2:ℝ) := by norm_num
  have high : (1/2:ℝ) < 1 := by norm_num
  refine ((summable_geometric_of_lt_one low high).sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ?_
  rw [tsum_geometric_of_lt_one low high]
  norm_num

theorem segment_bound (i d : ℕ) (x : Ω) : ‖segment B i d x‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (show 0 ≤ segment B i d x from
    Finset.sum_nonneg fun a _ => (part B i x a).1)]
  exact (Finset.sum_le_sum fun a _ => (part B i x a).2).trans (half_bound d)

theorem limit (i : ℕ) (x : Ω) : Tendsto (fun d => segment B i d x) atTop (𝓝 (weight B i x)) :=
  (converges B i x).hasSum.tendsto_sum_nat

theorem pay {i a : ℕ} {x : Ω} (hit : x ∈ B (i+a)) : (1/2:ℝ)^a ≤ weight B i x := by
  have le := (converges B i x).le_tsum a (fun j _ => (part B i x j).1)
  simpa only [piece,Set.indicator_of_mem hit,mul_one] using le


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! The infinite weighted tail remains word-measurable and has
the expected integral, by a uniform bound independent of the word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus


variable {Ω : Type*} [MeasurableSpace Ω] {W : Cells Ω}
    {B : ℕ → Set Ω} (μ : Measure Ω) [IsFiniteMeasure μ]

def events (W : Cells Ω) (B : ℕ → Set Ω) :=
  ∀ i x y, y ∈ W.atPoint x → (y ∈ B i ↔ x ∈ B i)

theorem events.meas (h : events W B) (i : ℕ) : MeasurableSet (B i) := by
  apply Angles.cells_measurable W
  exact fun x hx y hy => (h i x y hy).mpr hx

theorem events.known (h : events W B) (i : ℕ) : W.Known (weight B i) := by
  intro x y hy
  exact tsum_congr fun j => by
    simp only [piece,Set.indicator,h (i+j) x y hy]

theorem events.integrable (h : events W B) (i a : ℕ) :
    Integrable (fun x => piece B i x a) μ :=
  ((integrable_const (1:ℝ)).indicator (h.meas (i+a))).const_mul _

theorem events.segment_int (h : events W B) (i d : ℕ) :
    Integrable (segment B i d) μ :=
  integrable_finset_sum _ fun a _ => h.integrable μ i a

theorem events.segment_formula (h : events W B) (i d : ℕ) :
    (∫ x, segment B i d x ∂μ) = ∑ a ∈ Finset.range d, (1/2:ℝ)^a * μ.real (B (i+a)) := by
  unfold segment
  rw [integral_finset_sum _ (fun a _ => h.integrable μ i a)]
  exact Finset.sum_congr rfl fun a _ => by
    simp only [piece,integral_const_mul,integral_indicator (h.meas _),setIntegral_const,
      smul_eq_mul,mul_one]

theorem events.means (h : events W B) (i : ℕ) :
    Tendsto (fun d => ∫ x, segment B i d x ∂μ) atTop (𝓝 (∫ x, weight B i x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (F := segment B i) (f := weight B i)
    (fun _ => 2) (fun d => (h.segment_int μ i d).aestronglyMeasurable)
    (integrable_const _) (fun d => ae_of_all _ (segment_bound B i d))
    (ae_of_all _ (limit B i))


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! A unit-cost annular cover contributes at most two to the
whole weighted budget, independently of offset or stopping depth. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus


variable {Ω : Type*} [MeasurableSpace Ω] {W : Cells Ω}
    {B : ℕ → Set Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
variable {H : ℝ}

def expense (B : ℕ → Set Ω) (H : ℝ) :=
  ∀ d : ℕ, (∑ i ∈ Finset.range d, μ.real (B i)) ≤ H

omit [IsFiniteMeasure μ] in
theorem expense.nn (b : expense μ B H) : 0 ≤ H := by
  simpa using b 0

omit [IsFiniteMeasure μ] in
theorem expense.shift (b : expense μ B H) (a d : ℕ) :
    (∑ i ∈ Finset.range d, μ.real (B (i+a))) ≤ H := by
  have e := b (a+d)
  rw [Finset.sum_range_add] at e
  have z : 0 ≤ ∑ i ∈ Finset.range a, μ.real (B i) :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  simpa only [Nat.add_comm a] using (le_add_of_nonneg_left z).trans e

theorem events.finite (h : events W B) (b : expense μ B H) (s d : ℕ) :
    (∑ i ∈ Finset.range d, ∫ z, segment B i s z ∂μ) ≤ 2*H := by
  simp_rw [h.segment_formula μ]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (half_bound s) (b.nn μ))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b.shift μ a d) (by positivity)

theorem events.bound (h : events W B) (b : expense μ B H) (d : ℕ) :
    Weave.budget μ (weight B) d ≤ 2*H := by
  have t := tendsto_finset_sum (Finset.range d) (fun i _ => h.means μ i)
  exact le_of_tendsto_of_tendsto' t tendsto_const_nhds (fun s => h.finite μ b s d)


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! At the last fine mesh before the first failure at least one
endpoint is covered. Its discounted contribution is large enough
for every coordinate, even if another coordinate caused the failure. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus


theorem transition {p : ℕ → Prop} (start : p 0) (fails : ∃ a, ¬p a) :
    ∃ a, p a ∧ ¬p (a+1) := by
  by_contra! h
  have all : ∀ a, p a := Nat.rec start h
  exact fails.elim fun a ha => ha (all a)

theorem sqrt_discount {d : ℝ} {n a : ℕ} (small : 4^(n+a) * d ≤ 1) :
    Real.sqrt (4^n * d) ≤ (1/2:ℝ)^a := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [←pow_mul,Nat.mul_comm,pow_mul,show ((1/2:ℝ)^2) = 1/4 by norm_num,
    div_pow,one_pow,le_div_iff₀ (by positivity)]
  rwa [pow_add,mul_right_comm] at small

variable {Ω : Type*} {B : ℕ → Set Ω} {x y : Ω} {i n : ℕ}

theorem scalar {d : ℝ} (nn : 0 ≤ d) {p : ℕ → Prop}
    (start : p 0) (small : ∀ a, p a → 4^(n+a) * d ≤ 1)
    (cover : ∀ a, p a → ¬p (a+1) → x ∈ B (i+a) ∨ y ∈ B (i+a)) :
    Real.sqrt (4^n * d) ≤ weight B i x + weight B i y := by
  rcases nn.eq_or_lt with zero|pos
  · rw [←zero,mul_zero,Real.sqrt_zero]
    exact add_nonneg (weight_nn _ _ _) (weight_nn _ _ _)
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const pos
  obtain ⟨m,large⟩ := (t.eventually (eventually_gt_atTop 1)).exists
  have fails : ¬p m := fun ok => large.not_ge ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_add_left m n)) nn).trans (small m ok))
  obtain ⟨a,ha,stop⟩ := transition start ⟨m,fails⟩
  refine (sqrt_discount (small a ha)).trans ?_
  rcases cover a ha stop with hit|hit
  · exact (pay B hit).trans (le_add_of_nonneg_right (weight_nn B i y))
  exact (pay B hit).trans (le_add_of_nonneg_left (weight_nn B i x))


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! Replace the pointwise weight hypothesis by vertex covers
of the edges lying in one annulus of the joint coordinate box. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus


variable {Ω J T : Type*} [MeasurableSpace Ω]
    {W R : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
    {offset : ℕ} {B : ℕ → Set Ω}

def screen (R : Cells Ω) (Y : J → Ω → ℝ) (X : T → Ω → ℝ)
    (offset : ℕ) (B : ℕ → Set Ω) :=
  ∀ j x, ∀ y ∈ R.atPoint x, close Y X (offset+j) x y →
    ¬close Y X (offset+j+1) x y → x ∈ B j ∨ y ∈ B j

theorem screen.pays (h : screen R Y X offset B) {P : Cells Ω} {i : ℕ}
    (sub : P.refines R) (my : fine Y P (offset+i)) (mx : fine X P (offset+i)) :
    controlled Y P (offset+i) (weight B i) ∧ controlled X P (offset+i) (weight B i) := by
  have cost (x y : Ω) (hy : y ∈ P.atPoint x) (d : ℝ) (nn : 0 ≤ d)
      (component : ∀ a, close Y X (offset+i+a) x y → 4^(offset+i+a) * d ≤ 1) :
      Real.sqrt (4^(offset+i) * d) ≤ weight B i x + weight B i y := by
    refine scalar (p := fun a => close Y X (offset+i+a) x y) nn
      ⟨my x y hy,mx x y hy⟩ component ?_
    intro a ok no
    apply h (i+a) x y (sub x hy)
    · rwa [←Nat.add_assoc]
    rw [←Nat.add_assoc]
    exact no
  exact ⟨fun x y hy j => cost x y hy _ (abs_nonneg _) (fun _ e => e.1 j),
    fun x y hy t => cost x y hy _ (abs_nonneg _) (fun _ e => e.2 t)⟩

theorem inputs (start : W.refines R) (move : ∀ j, W.Known (Y j))
    (fix : ∀ t, W.Known (X t)) (my : fine Y R offset) (mx : fine X R offset)
    (ev : events W B) (hit : screen R Y X offset B) :
    Weave.Data W R Y X offset (weight B) :=
  ⟨start,move,fix,ev.known,weight_nn B,my,mx,
    fun _ _ sub left right => hit.pays sub left right⟩


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! It suffices to cover pairs of retained words. Extending every
cover to the discarded words costs exactly zero. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus


variable {Ω J T : Type*} [MeasurableSpace Ω]
    {W R : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
    {offset : ℕ} {B : ℕ → Set Ω}
variable (μ : Measure Ω) [IsFiniteMeasure μ] {H : ℝ}

def retained (W R : Cells Ω) (Y : J → Ω → ℝ) (X : T → Ω → ℝ)
    (offset : ℕ) (B : ℕ → Set Ω) :=
  ∀ j x, ∀ y ∈ R.atPoint x, 0 < μ.real (W.atPoint x) → 0 < μ.real (W.atPoint y) →
    close Y X (offset+j) x y → ¬close Y X (offset+j+1) x y → x ∈ B j ∨ y ∈ B j

def enlarge (W : Cells Ω) (B : ℕ → Set Ω) (i : ℕ) :=
  {x | x ∈ B i ∨ ¬0 < μ.real (W.atPoint x)}

omit [IsFiniteMeasure μ] in
theorem events.augmented (ev : events W B) : events W (enlarge μ W B) := by
  intro i x y hy
  simp only [enlarge,mem_setOf_eq,ev i x y hy,W.stable hy]

theorem expense.augmented (b : expense μ B H) (W : Cells Ω) :
    expense μ (enlarge μ W B) H := by
  intro d
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) (b d)
  intro i _
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [Angles.live_ae μ W] with x hx
  exact propext (show x ∈ B i ∨ ¬0 < μ.real (W.atPoint x) ↔ x ∈ B i by simp [hx])

omit [IsFiniteMeasure μ] in
theorem retained.screen (h : retained μ W R Y X offset B) :
    Annulus.screen R Y X offset (enlarge μ W B) := by
  intro i x y hy hf fail
  by_cases hx : 0 < μ.real (W.atPoint x)
  · by_cases hz : 0 < μ.real (W.atPoint y)
    · exact (h i x y hy hx hz hf fail).imp Or.inl Or.inl
    exact Or.inr (Or.inr hz)
  exact Or.inl (Or.inr hx)

theorem build (start : W.refines R) (move : ∀ j, W.Known (Y j))
    (fix : ∀ t, W.Known (X t)) (my : fine Y R offset) (mx : fine X R offset)
    (ev : events W B) (hit : retained μ W R Y X offset B) (b : expense μ B H) :
    ∃ w, Weave.Data W R Y X offset w ∧ ∀ d, Weave.budget μ w d ≤ 2*H := by
  have e := ev.augmented μ
  exact ⟨_,inputs start move fix my mx e (hit.screen μ),e.bound μ (b.augmented μ W)⟩


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! Initial information, backward covers and packet tests.
The input to the final information estimate has no conditional
word sampling, threshold shifts or tree hypothesis. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


open Levels Rare

open Weave
namespace Annulus

structure Certificate (r : ClockRange s) (norm : Layout.normalized s c)
    (p : Process A) (V : Plane K) (g : ℕ → ℕ) (D : ℝ)
    (J U T : Type*) [Fintype J] [Fintype U] [Fintype T]
    (C M : ℕ) (κ low : ℝ) (n : ℕ) where
  keep : Measure (Path A)
  law : Measure (Path A)
  [keepFinite : IsFiniteMeasure keep]
  [lawFinite : IsFiniteMeasure law]
  sub : keep ≤ p.law
  cover : covers (words A n) keep law
  density : Dominates p.law law D
  small : law.real univ ≤ 1
  mass : floorMass law (words A n) (C*(n+1))
  observe : Cells (Path A)
  capture : ∃ R, (((sourcePoint r (normalized norm V)).read R).pair
    (gap A n (g n))).refines observe
  a : A → RatioMark J
  v : A → Space J
  E : Space J →ₗ[ℝ] (U → ℝ)
  X : T → Path A → ℝ
  root : Cells (Path A)
  offset : ℕ
  start : (words A n).refines root
  grid : root.refines (Natural.word s (offsets c V) n)
  fixed : ∀ t, (words A n).Known (X t)
  moving_box : Mesh.fine (Mesh.readings a v E n) root offset
  fixed_box : Mesh.fine X root offset
  entries : ℕ
  code : Copies.coded root X (Fin entries)
  B : ℕ → Set (Path A)
  H : ℝ
  events : Annulus.events (words A n) B
  screen : retained law (words A n) root (Mesh.readings a v E n) X offset B
  budget : expense law B H
  packet : Weave.Data.localTests law observe root a v E X n offset C M κ low
  decode : ∀ x, ∀ y ∈ root.atPoint x,
    (∀ j, Mesh.readings a v E n j y = Mesh.readings a v E n j x) →
    (∀ t, X t y = X t x) → y ∈ (productLabel (induced s c V) n).atPoint x

attribute [instance] Certificate.keepFinite Certificate.lawFinite


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! The finite-scale consequence of the geometric certificate,
including its initial, conditional and lost masses. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


open Levels Rare

open Weave
namespace Annulus


theorem enumerate {Ω T I : Type*} [MeasurableSpace Ω] [Fintype I] {R : Cells Ω}
    {X : T → Ω → ℝ} (h : Copies.coded R X I) :
    Copies.coded R X (Fin (Fintype.card I)) := by
  let e := Fintype.equivFin I
  intro C hc
  obtain ⟨v,ok⟩ := h C hc
  refine ⟨v ∘ e.symm,?_⟩
  intro x hx
  obtain ⟨S,he⟩ := ok x hx
  refine ⟨S.image e,?_⟩
  rw [he,Finset.sum_image e.injective.injOn]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

namespace Certificate
variable {J U T : Type*} [Fintype J] [Fintype U] [Fintype T]
variable {r : ClockRange s} {norm : Layout.normalized s c}
    {p : Process A} {V : Plane K} {g : ℕ → ℕ} {D : ℝ}
    {C M : ℕ} {κ low : ℝ} {n : ℕ}
    (q : Certificate r norm p V g D J U T C M κ low n)

def initialCost := entropy q.law univ q.root (Natural.word s (offsets c V) n)

def lost := (p.law - q.keep).real univ * (Real.log (Fintype.card A) / Real.log 2)

theorem trial {k : ℕ} (hk : 0 < k)
    (cap : priceFactor (U × Option J) * (2*q.H) ≤ 2^(C*(n+1)))
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ low) :
    ∃ t : Trial r norm p V g D (1/32) n,
      t.initialCost = q.initialCost ∧
      t.rejected ≤ 1/32 * Weave.bill (U × Option J) T k M κ low q.entries (2*q.H) ∧
      t.lost = q.lost := by
  obtain ⟨w,h,fees⟩ := build q.law q.start (Mesh.known q.a q.v q.E n)
    q.fixed q.moving_box q.fixed_box q.events q.screen q.budget
  have out := Weave.trial r norm p q.sub q.cover q.density q.capture h q.code hk
    q.small q.mass cap fees pos hm even many hr q.packet q.grid q.decode
  rw [Fintype.card_fin] at out
  exact out

end Certificate

end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! The apparent circularity in k disappears by separating the
dictionary rate from the annular charge. Choose k first, then the
annular tolerance. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus

open Rare

variable (J T : Type*) [Fintype J] [Fintype T] {M C : ℕ} {κ low ε : ℝ}

def slope (b M k : ℕ) (κ low : ℝ) :=
  (1 + Tree.weight b M κ low) * dictionary k / k

def charge (M k : ℕ) (κ low : ℝ) :=
  let b := Weave.width J T
  (1 + Tree.weight b M κ low) * Fixed.coefficient T k / k +
    (2 * Tree.weight b M κ low + (Real.log 2)⁻¹ * b) * priceFactor J

def constant (b : ℕ) := (b:ℝ) * (2 / Real.log 2)

theorem price (M k : ℕ) (κ low N H : ℝ) :
    Weave.bill J T k M κ low N H =
      slope (Weave.width J T) M k κ low * N + charge J T M k κ low * H +
        constant (Weave.width J T) := by
  unfold Weave.bill fixedPart slope charge constant
  ring

theorem slope_nonneg (b k : ℕ) (hm : 0 < M) (hp : 0 < κ) (hl : 0 ≤ low) :
    0 ≤ slope b M k κ low :=
  div_nonneg (mul_nonneg (add_nonneg zero_le_one (Tree.weight_nn b hm hp hl))
    (dictionary_nn _)) (Nat.cast_nonneg _)

theorem charge_nonneg (k : ℕ) (hm : 0 < M) (hp : 0 < κ) (hl : 0 ≤ low) :
    0 ≤ charge J T M k κ low := by
  have a := Tree.weight_nn (Weave.width J T) hm hp hl
  have t := log_two_pos
  unfold charge Fixed.coefficient Fixed.factorK priceFactor
  dsimp only
  positivity

theorem tuning (b M : ℕ) (κ low L : ℝ) (pos : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ slope b M k κ low * L ≤ ε := by
  have t := Similarity.negligible ((1 + Tree.weight b M κ low)*L)
  obtain ⟨k,rate,hk⟩ := ((t.eventually_lt_const pos).and (eventually_gt_atTop 0)).exists
  refine ⟨k,hk,le_of_eq_of_le ?_ rate.le⟩
  unfold slope dictionary
  ring

theorem tail (b : ℕ) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, constant b ≤ ε*n := by
  have t : Tendsto (fun n : ℕ => constant b/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_lt_const pos,eventually_gt_atTop 0] with n hn positive
  exact ((div_lt_iff₀ (by exact_mod_cast positive : (0:ℝ)<n)).mp hn).le

theorem slack {a : ℝ} (nn : 0 ≤ a) (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (H : ℝ), H ≤ δ*n → a*(2*H) ≤ ε*n := by
  have p : 0 < a*2 + 1 := by positivity
  refine ⟨ε / (a*2+1),div_pos pos p,?_⟩
  intro n H h
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a*2)).trans ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [←mul_div_assoc,div_le_iff₀ p]
  linarith only [pos]


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! Select a common trial tolerance before asking for a word
length. Any later large word length with this tolerance works. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Weave Mesh Filter Topology
namespace Annulus


variable (J T : Type*) [Fintype J] [Fintype T] {M C : ℕ} {κ low ε : ℝ}

theorem exponential (C n : ℕ) (hc : 0 < C) : (n:ℝ) ≤ 2^(C*(n+1)) := by
  have le : n ≤ C * (n+1) :=
    (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hc)
  exact_mod_cast le.trans (Nat.lt_two_pow_self.le)

theorem selection (L : ℝ) (pos : 0 < ε) (hc : 0 < C)
    (hm : 0 < M) (hp : 0 < κ) (hl : 0 ≤ low) :
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N H : ℝ,
      N ≤ L*n → H ≤ δ*n →
      priceFactor J * (2*H) ≤ 2^(C*(n+1)) ∧
      Weave.bill J T k M κ low N (2*H) ≤ ε*n := by
  have third : 0 < ε/3 := by positivity
  obtain ⟨k,hk,small⟩ := tuning (Weave.width J T) M κ low L third
  obtain ⟨δ,hδ,annular⟩ := slack (charge_nonneg J T k hm hp hl) third
  obtain ⟨ρ,hρ,cap⟩ := slack (show 0 ≤ priceFactor J by unfold priceFactor; positivity)
    (show (0:ℝ) < 1 by norm_num)
  refine ⟨k,hk,min δ ρ,lt_min hδ hρ,?_⟩
  filter_upwards [tail (Weave.width J T) third] with n last
  intro N H size cost
  have scaled (a) (ha : min δ ρ ≤ a) := cost.trans
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n))
  constructor
  · have e := cap n H (scaled ρ (min_le_right _ _))
    rw [one_mul] at e
    exact e.trans (exponential C n hc)
  have fixed := mul_le_mul_of_nonneg_left size (slope_nonneg (Weave.width J T) k hm hp hl)
  rw [←mul_assoc] at fixed
  have first := fixed.trans (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n))
  have second := annular n H (scaled δ (min_le_left _ _))
  rw [price]
  linarith only [first,second,last]


end Annulus
end CutOverlaps.Dictionary.MetricCode
end

/-! A geometric criterion at arbitrarily large word lengths.
The number of block entries may have an arbitrary fixed linear
coefficient, chosen before the annular tolerance. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


open Levels Rare

open Weave
namespace Annulus


def evidence (r : ClockRange s) (norm : Layout.normalized s c)
    (p : Process A) (V : Plane K) (J U T : Type*)
    [Fintype J] [Fintype U] [Fintype T] :=
  ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℕ) (D : ℝ) (C M : ℕ) (κ low L : ℝ),
    Information.Short g ∧ 0 ≤ D ∧ 0 < C ∧ 0 < M ∧ Even M ∧ 0 < κ ∧
      16 ≤ κ * M ∧ 32 ≤ low ∧
      ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ n ≥ m,
        ∃ q : Certificate r norm p V g D J U T C M κ low n,
          q.initialCost ≤ ε*n ∧ q.lost ≤ ε ∧ (q.entries:ℝ) ≤ L*n ∧ q.H ≤ δ*n

theorem evidence.available {V : Plane K} {J U T : Type*}
    [Fintype J] [Fintype U] [Fintype T] (h : evidence r norm p V J U T) :
    MetricCode.available r norm p V := by
  intro ε pos
  obtain ⟨g,D,C,M,κ,low,L,short,nn,hc,hm,even,hp,many,high,find⟩ := h ε pos
  obtain ⟨k,hk,δ,hd,good⟩ := selection (U × Option J) T L pos hc hm hp
    (show 0 ≤ low by linarith only [high])
  obtain ⟨N,ok⟩ := eventually_atTop.mp good
  refine ⟨g,D,1/32,short,nn,by norm_num,?_⟩
  intro m
  obtain ⟨n,large,q,start,lost,size,annular⟩ := find δ hd (max N m)
  obtain ⟨cap,cost⟩ := ok n ((le_max_left _ _).trans large) _ _ size annular
  obtain ⟨t,first,fees,last⟩ := q.trial hk cap hp hm even many high
  exact ⟨n,(le_max_right _ _).trans large,t,first.trans_le start,
    fees.trans (mul_le_mul_of_nonneg_left cost (by norm_num)),last.trans_le lost⟩

include norm in
theorem span_of_evidence (contract : ∀ a, (s a).ratio < 1) (hp : p.Positive)
    {L : Plane K} (l : invariant s L) {b : A → Space K} (into : ∀ i, b i ∈ L)
    {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)
    (build : ∀ V, Lᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
      0 < rateOf (normalRotation v) p → strictAbove r norm p V →
      ∃ (J U T : Type*) (_ : Fintype J) (_ : Fintype U) (_ : Fintype T),
        evidence r norm p V J U T) : onSpan l into p := by
  apply span_of_trials r norm p contract hp l into pos eq
  intro V le v dim rate high
  obtain ⟨J,U,T,fj,fu,ft,ok⟩ := build V le v dim rate high
  exact evidence.available r norm p ok


end Annulus
end CutOverlaps.Dictionary.MetricCode
end
