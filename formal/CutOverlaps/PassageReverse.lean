import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A reverse convergence principle for real observables. Events are pulled back exactly, without taking completions. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {L : ℕ → X → Y} {f : ℕ → X → ℝ} {g : X → ℝ}

/-- A set observable through a map. -/
def Visible (F : X → Y) (B : Set X) : Prop :=
  ∃ S, MeasurableSet S ∧ F ⁻¹' S = B

namespace Visible
variable {F : X → Y} {B C : Set X}

theorem measurable (b : Visible F B) (m : Measurable F) : MeasurableSet B := by
  obtain ⟨S,h,rfl⟩ := b
  exact m h

omit [MeasurableSpace X]

theorem diff (b : Visible F B) (c : Visible F C) : Visible F (B \ C) := by
  obtain ⟨S,h,rfl⟩ := b
  obtain ⟨T,k,rfl⟩ := c
  exact ⟨_,h.diff k,rfl⟩

theorem union (b : Visible F B) (c : Visible F C) : Visible F (B ∪ C) := by
  obtain ⟨S,h,rfl⟩ := b
  obtain ⟨T,k,rfl⟩ := c
  exact ⟨_,h.union k,rfl⟩

theorem iUnion {B : ℕ → Set X} (h : ∀ i, Visible F (B i)) :
    Visible F (⋃ i, B i) := by
  choose S m v using h
  exact ⟨_,MeasurableSet.iUnion m,by rw [preimage_iUnion]; simp_rw [v]⟩

theorem iInter {B : ℕ → Set X} (h : ∀ i, Visible F (B i)) :
    Visible F (⋂ i, B i) := by
  choose S m v using h
  exact ⟨_,MeasurableSet.iInter m,by rw [preimage_iInter]; simp_rw [v]⟩

end Visible

/-- A decreasing sequence of observations. -/
structure Decreasing (L : ℕ → X → Y) : Prop where
  m : ∀ n, Measurable (L n)
  step : ∀ n B, Visible (L (n+1)) B → Visible (L n) B

namespace Decreasing

theorem earlier (d : Decreasing L) {n j : ℕ} {B : Set X} (h : n ≤ j)
    (b : Visible (L j) B) : Visible (L n) B := by
  induction j, h using Nat.le_induction with
  | base => exact b
  | succ j _ ih => exact ih (d.step j B b)

end Decreasing

namespace Excursion

def hit (E : ℕ → Set X) (n k : ℕ) := {x | ∃ i < k, x ∈ E (n+i)}
def later (E : ℕ → Set X) (n : ℕ) := ⋃ k, hit E n k
def recurrent (E : ℕ → Set X) := ⋂ n, later E n

variable {E : ℕ → Set X} {n k : ℕ}

section
omit [MeasurableSpace X]

theorem hit_zero (E : ℕ → Set X) (n : ℕ) : hit E n 0 = ∅ := by
  ext
  simp [hit]

theorem split (E : ℕ → Set X) (n k : ℕ) :
    hit E n (k+1) = E n ∪ hit E (n+1) k := by
  ext x
  constructor
  · rintro ⟨_|i,h,b⟩
    · exact Or.inl b
    exact Or.inr ⟨i,by omega,by rwa [show n+1+i = n+(i+1) by omega]⟩
  · rintro (b | ⟨i,h,b⟩)
    · exact ⟨0,by omega,b⟩
    exact ⟨i+1,by omega,by rwa [show n+(i+1) = n+1+i by omega]⟩

theorem longer (E : ℕ → Set X) (n : ℕ) : Monotone (hit E n) := by
  rintro k j h x ⟨i,l,b⟩
  exact ⟨i,l.trans_le h,b⟩

theorem earlier (E : ℕ → Set X) : Antitone (later E) := by
  intro n j h x b
  obtain ⟨k,i,l,hi⟩ := mem_iUnion.mp b
  exact mem_iUnion.mpr ⟨j+i+1,j+i-n,by omega,by rwa [show n+(j+i-n) = j+i by omega]⟩

end

theorem hit_visible (d : Decreasing L) (h : ∀ n, Visible (L n) (E n))
    (n k : ℕ) : Visible (L n) (hit E n k) := by
  induction k generalizing n with
  | zero => rw [hit_zero]; exact ⟨∅,MeasurableSet.empty,rfl⟩
  | succ k ih => rw [split]; exact (h n).union (d.step _ _ (ih (n+1)))

theorem tail (d : Decreasing L) (h : ∀ n, Visible (L n) (E n))
    (n : ℕ) : Visible (L n) (recurrent E) := by
  have eq : recurrent E = ⋂ i, later E (n+i) := by
    refine Subset.antisymm (subset_iInter fun i => iInter_subset _ (n+i)) ?_
    exact subset_iInter fun j => (iInter_subset _ j).trans (earlier E (by omega : j ≤ n+j))
  rw [eq]
  exact Visible.iInter fun i => d.earlier (Nat.le_add_right n i)
    (Visible.iUnion (hit_visible d h _))

end Excursion
end CutOverlaps.History.Junction.Rotor
end

/-! Reverse maximal inequality by the last visit, including its infinite-horizon version. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {L : ℕ → X → Y} {f : ℕ → X → ℝ} {g : X → ℝ}

namespace Excursion
variable {E : ℕ → Set X}

/-- Partition the finite union by the last visit. At time n both the event
itself and all later visits are visible. -/
theorem last_visit (d : Decreasing L) (h : ∀ n, Visible (L n) (E n))
    (ig : Integrable g μ)
    (test : ∀ n B, Visible (L n) B → B ⊆ E n → 0 ≤ ∫ x in B, g x ∂μ)
    (n k : ℕ) : 0 ≤ ∫ x in hit E n k, g x ∂μ := by
  induction k generalizing n with
  | zero => simp [hit_zero]
  | succ k ih =>
    have later := hit_visible d h (n+1) k
    have id : E n ∪ hit E (n+1) k = (E n \ hit E (n+1) k) ∪ hit E (n+1) k := by
      ext x
      simp only [mem_union,mem_diff]
      tauto
    rw [split,id,setIntegral_union disjoint_sdiff_left (later.measurable (d.m _))
      ig.integrableOn ig.integrableOn]
    exact add_nonneg (test n _ ((h n).diff (d.step n _ later)) diff_subset) (ih _)

theorem maximum (d : Decreasing L) (h : ∀ n, Visible (L n) (E n))
    (ig : Integrable g μ)
    (test : ∀ n B, Visible (L n) B → B ⊆ E n → 0 ≤ ∫ x in B, g x ∂μ) :
    0 ≤ ∫ x in recurrent E, g x ∂μ := by
  have m (n k : ℕ) := (hit_visible d h n k).measurable (d.m _)
  have ml (n : ℕ) : MeasurableSet (later E n) := MeasurableSet.iUnion (m n)
  refine ge_of_tendsto' (tendsto_setIntegral_of_antitone ml (earlier E)
    ⟨0,ig.integrableOn⟩) fun n => ?_
  exact ge_of_tendsto' (tendsto_setIntegral_of_monotone (m n) (longer E n)
    ig.integrableOn) (last_visit d h ig test n)

omit [MeasurableSpace X] in
theorem eventually_avoids {x : X} (hx : x ∉ recurrent E) :
    ∀ᶠ n in atTop, x ∉ E n := by
  rw [recurrent, mem_iInter] at hx
  obtain ⟨n,h⟩ := not_forall.mp hx
  exact eventually_atTop.2 ⟨n,fun j hj b => h (mem_iUnion.mpr
    ⟨j+1,j-n,by omega,by rwa [Nat.add_sub_of_le hj]⟩)⟩

end Excursion
end CutOverlaps.History.Junction.Rotor
end

/-! Reverse convergence from integral identities on the exact, uncompleted factors. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {L : ℕ → X → Y} {f : ℕ → Y → ℝ} {g : X → ℝ}

/-- The tail field need not be trivial. Orthogonality to the field is enough. -/
structure Reverse (μ : Measure X) (L : ℕ → X → Y) (g : X → ℝ) (f : ℕ → Y → ℝ) : Prop where
  observations : Decreasing L
  input : Integrable g μ
  m : ∀ n, Measurable (f n)
  output : ∀ n, Integrable (fun x => f n (L n x)) μ
  pair : ∀ n S, MeasurableSet S →
    (∫ x in L n ⁻¹' S, g x ∂μ) = ∫ x in L n ⁻¹' S, f n (L n x) ∂μ
  tail : ∀ B, (∀ n, Visible (L n) B) → (∫ x in B, g x ∂μ) = 0

namespace Reverse

theorem neg (h : Reverse μ L g f) : Reverse μ L (fun x => -g x) (fun n y => -f n y) := by
  refine ⟨h.observations,h.input.neg,fun n => (h.m n).neg,fun n => (h.output n).neg,?_,?_⟩
  · intro n S m
    rw [integral_neg,integral_neg,h.pair n S m]
  · intro B b
    rw [integral_neg,h.tail B b,neg_zero]

variable [IsFiniteMeasure μ]

theorem upper (h : Reverse μ L g f) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n (L n x) ≤ a := by
  let E := fun n => {x | a < f n (L n x)}
  have b (n : ℕ) : Visible (L n) (E n) :=
    ⟨_,measurableSet_lt measurable_const (h.m n),rfl⟩
  have d := h.observations
  have bound : 0 ≤ ∫ x in Excursion.recurrent E, g x - a ∂μ := by
    refine Excursion.maximum d b (h.input.sub (integrable_const a)) ?_
    rintro n _ ⟨S,m,rfl⟩ sub
    rw [integral_sub h.input.integrableOn (integrable_const _),h.pair n S m]
    exact sub_nonneg.mpr (setIntegral_mono_on (integrable_const _) (h.output n).integrableOn
      (d.m _ m) fun x hx => le_of_lt (sub hx))
  rw [integral_sub h.input.integrableOn (integrable_const _),h.tail _ (Excursion.tail d b),
    setIntegral_const,smul_eq_mul] at bound
  have z : μ (Excursion.recurrent E) = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm ?_ measureReal_nonneg)
    exact le_of_not_gt fun t => not_lt_of_ge bound (sub_neg.mpr (mul_pos t ha))
  have ae : ∀ᵐ x ∂μ, x ∉ Excursion.recurrent E := by simpa [ae_iff] using z
  filter_upwards [ae] with x hx
  exact (Excursion.eventually_avoids hx).mono fun _ b => le_of_not_gt b

theorem tendsto (h : Reverse μ L g f) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n (L n x)) atTop (𝓝 0) := by
  let t := fun j : ℕ => (1:ℝ) / (j+1)
  have pos : ∀ j, 0 < t j := fun j => by unfold t; positivity
  have cv : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ae_all_iff.mpr (fun j => h.upper (pos j)),
    ae_all_iff.mpr (fun j => h.neg.upper (pos j))] with x u l
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨j,hj⟩ := (cv.eventually (gt_mem_nhds (neg_pos.mpr ha))).exists
    exact (l j).mono fun n hn => neg_lt_neg_iff.mp (lt_of_le_of_lt hn hj)
  · obtain ⟨j,hj⟩ := (cv.eventually (gt_mem_nhds ha)).exists
    exact (u j).mono fun n hn => lt_of_le_of_lt hn hj

end Reverse
end CutOverlaps.History.Junction.Rotor
end
