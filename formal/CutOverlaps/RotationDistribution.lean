import CutOverlaps.RotationAlignment
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! Independent blocks can be trimmed once and for all tests by a
single event. A total variation perturbation only affects its mass. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {D η : ℝ}

theorem trim (nn : 0 ≤ D)
    (bound : ∀ E, MeasurableSet E → Q.real E ≤ D * P.real E + η) :
    ∃ S, MeasurableSet S ∧ Q.real Sᶜ ≤ 2*η ∧ Dominates P (Q.restrict S) (2*D) := by
  let c : ℝ≥0 := ⟨2*D,by positivity⟩
  obtain ⟨S,mS,lo,hi⟩ := hahn_decomposition (c • P) Q
  refine ⟨S,mS,?_,?_⟩
  · have le : (c • P).real Sᶜ ≤ Q.real Sᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hi _ mS.compl Subset.rfl)
    rw [measureReal_nnreal_smul_apply] at le
    change 2*D * P.real Sᶜ ≤ _ at le
    linarith only [le,bound Sᶜ mS.compl]
  intro E mE
  have h : (Q.restrict S).real E ≤ (c • P).real E := by
    apply ENNReal.toReal_mono (measure_ne_top (c • P) _)
    rw [Measure.restrict_apply mE]
    exact (lo _ (mE.inter mS) inter_subset_right).trans (measure_mono inter_subset_left)
  rw [measureReal_nnreal_smul_apply] at h
  exact h

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! A word-conditional no-loss estimate and its exceptional mass.
All sets below depend only on the coarse word label. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {Ω : Type*} [MeasurableSpace Ω] (W : Cells Ω) (Q : Measure Ω)
    [IsFiniteMeasure Q] (S : Set Ω) (η : ℝ)

def closedOn (W : Cells Ω) (B : Set Ω) := ∀ x ∈ B, W.atPoint x ⊆ B

def good := {x | Q.real (W.atPoint x ∩ Sᶜ) ≤ η * Q.real (W.atPoint x)}

omit [IsFiniteMeasure Q] in
theorem good_closed : closedOn W (good W Q S η) := by
  intro x hx y hy
  rw [good,mem_setOf_eq,W.stable hy]
  exact hx

theorem few_bad (mS : MeasurableSet S) : η * Q.real (good W Q S η)ᶜ ≤ Q.real Sᶜ := by
  have m := (Angles.cells_measurable W (good_closed W Q S η)).compl
  rw [←W.mass_sum Q m,Finset.mul_sum]
  have bound (B : Set Ω) (hB : B ∈ W.parts) :
      η * Q.real ((good W Q S η)ᶜ ∩ B) ≤ Q.real (Sᶜ ∩ B) := by
    rcases ((good W Q S η)ᶜ ∩ B).eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,measureReal_empty,mul_zero]
      exact measureReal_nonneg
    have h : η * Q.real (W.atPoint x) < Q.real (W.atPoint x ∩ Sᶜ) :=
      lt_of_not_ge hx.1
    have sub : B ⊆ (good W Q S η)ᶜ := by
      intro y hy z
      exact hx.1 (good_closed W Q S η y z (by rw [W.eq_of_mem hB hy]; exact hx.2))
    rw [W.eq_of_mem hB hx.2,inter_comm] at h
    rw [inter_eq_right.mpr sub]
    exact h.le
  refine (Finset.sum_le_sum bound).trans ?_
  exact le_of_eq (W.mass_sum Q mS.compl)

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! Restriction to a union of words preserves all within-word tests. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {Ω : Type*} [MeasurableSpace Ω] {W : Cells Ω} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {S T : Set Ω}

theorem closedOn.inter (a : closedOn W S) (b : closedOn W T) : closedOn W (S ∩ T) :=
  fun x hx _ hy => ⟨a x hx.1 hy,b x hx.2 hy⟩

theorem closedOn.compl (a : closedOn W S) : closedOn W Sᶜ :=
  fun x hx y hy h => hx (a y h (by rw [W.stable hy]; exact W.mem x))

theorem closedOn.meas (a : closedOn W S) : MeasurableSet S := Angles.cells_measurable W a

theorem covering (le : ∀ x, P.real (W.atPoint x) ≤ Q.real (W.atPoint x)) :
    covers W P Q := by
  intro B mB closed
  rw [←W.mass_sum P mB,←W.mass_sum Q mB]
  apply Finset.sum_le_sum
  intro U hU
  rcases (B ∩ U).eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,measureReal_empty,measureReal_empty]
  rw [←W.eq_of_mem hU hx.2,inter_eq_right.mpr (closed x hx.1)]
  exact le x

theorem closedOn.same (a : closedOn W S)
    (eq : ∀ x, P.real (W.atPoint x) = Q.real (W.atPoint x)) : P.real S = Q.real S :=
  le_antisymm (covering (fun x => (eq x).le) _ a.meas a)
    (covering (fun x => (eq x).ge) _ a.meas a)

omit [IsFiniteMeasure Q] in
theorem restricted (Q : Measure Ω) (S : Set Ω) {B : Set Ω} (mB : MeasurableSet B) :
    (Q.restrict S).real B = Q.real (B ∩ S) := by
  rw [Measure.real,Measure.restrict_apply mB]; rfl

omit [IsFiniteMeasure Q] in
theorem closedOn.mass (a : closedOn W S) (Q : Measure Ω) (x : Ω) :
    (Q.restrict S).real (W.atPoint x) = if x ∈ S then Q.real (W.atPoint x) else 0 := by
  rw [restricted Q S (W.meas x)]
  split
  · rename_i hx
    rw [inter_eq_left.mpr (a x hx)]
  · rename_i hx
    have e : W.atPoint x ∩ S = ∅ := eq_empty_of_forall_notMem fun y hy =>
      a.compl x hx hy.1 hy.2
    rw [e,measureReal_empty]

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! Charge only a vanishing fraction of the accepted marginal to
the loss term. No conditional renormalization of the source law
is required. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {W : Cells Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsFiniteMeasure Q] {S B : Set Ω} {η : ℝ}

theorem lower (mS : MeasurableSet S) {x : Ω} (ok : x ∈ good W Q S η) :
    (1-η) * Q.real (W.atPoint x) ≤ (Q.restrict S).real (W.atPoint x) := by
  rw [restricted Q S (W.meas x)]
  change Q.real (W.atPoint x ∩ Sᶜ) ≤ _ at ok
  linarith only [cut_mass Q (W.meas x) mS,ok]

theorem preserve (mS : MeasurableSet S) (pos : 0 < η) (small : η ≤ 1)
    (eq : ∀ x, P.real (W.atPoint x) = Q.real (W.atPoint x))
    (read : closedOn W B) (ok : B ⊆ good W Q S η) (few : P.real Bᶜ ≤ 3*η) :
    ∃ μ : Measure Ω, μ ≤ P ∧ covers W μ ((Q.restrict S).restrict B) ∧
      (P - μ).real univ ≤ 4*η := by
  let c : ℝ≥0 := ⟨1-η,sub_nonneg.mpr small⟩
  have bound : (c:ℝ) ≤ 1 := sub_le_self _ pos.le
  let μ := c • P.restrict B
  have sub : μ ≤ P := by
    refine Measure.le_iff.mpr fun T mT => ?_
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top _ _)).mp
    change (c • P.restrict B).real T ≤ P.real T
    rw [measureReal_nnreal_smul_apply,restricted P B mT]
    exact (mul_le_of_le_one_left measureReal_nonneg bound).trans
      (measureReal_mono inter_subset_left)
  refine ⟨μ,sub,covering ?_,?_⟩
  · intro x
    change (c • P.restrict B).real _ ≤ _
    rw [measureReal_nnreal_smul_apply,read.mass,read.mass]
    by_cases hx : x ∈ B
    · rw [if_pos hx,if_pos hx,eq]
      exact lower mS (ok hx)
    rw [if_neg hx,if_neg hx,mul_zero]
  have a : (P-μ).real univ + μ.real univ = 1 := by
    rw [←measureReal_add_apply,Measure.sub_add_cancel_of_le sub,probReal_univ]
  have t := measureReal_add_measureReal_compl (μ := P) read.meas
  rw [probReal_univ] at t
  have b : μ.real univ = (1-η) * P.real B := by
    rw [show μ = c • P.restrict B from rfl,measureReal_nnreal_smul_apply,
      restricted P B MeasurableSet.univ,univ_inter]
    rfl
  linarith only [a,b,t,few,mul_nonneg pos.le (show 0 ≤ 1 - P.real B from by
    rw [←t]; simp only [add_sub_cancel_left]; exact measureReal_nonneg)]

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! A retained word has at least half its original mass. Error
events for the trimmed test lose at most a factor two. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {Ω : Type*} [MeasurableSpace Ω] {W : Cells Ω} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {S B : Set Ω} {η : ℝ}

def conditional (W : Cells Ω) (P Q : Measure Ω) :=
  P ≤ Q ∧ ∀ x, 0 < P.real (W.atPoint x) → Q.real (W.atPoint x) ≤ 2 * P.real (W.atPoint x)

theorem consent (mS : MeasurableSet S) (small : η ≤ 1/2)
    (read : closedOn W B) (ok : B ⊆ good W Q S η) :
    conditional W ((Q.restrict S).restrict B) Q := by
  refine ⟨Measure.restrict_le_self.trans Measure.restrict_le_self,?_⟩
  intro x live
  rw [read.mass] at live ⊢
  by_cases hx : x ∈ B
  · rw [if_pos hx]
    linarith only [lower mS (ok hx),mul_le_mul_of_nonneg_right small
      (show 0 ≤ Q.real (W.atPoint x) from measureReal_nonneg)]
  rw [if_neg hx] at live
  exact (lt_irrefl _ live).elim

theorem conditional.error (h : conditional W P Q) {x : Ω} {E : Set Ω} {a : ℝ}
    (nn : 0 ≤ a) (test : Q.real (W.atPoint x ∩ E) ≤ a/2 * Q.real (W.atPoint x)) :
    P.real (W.atPoint x ∩ E) ≤ a * P.real (W.atPoint x) := by
  rcases (show 0 ≤ P.real (W.atPoint x) from measureReal_nonneg).eq_or_lt with z|live
  · rw [←z,mul_zero]
    exact (measureReal_mono inter_subset_left).trans z.ge
  have bound : P.real (W.atPoint x ∩ E) ≤ Q.real (W.atPoint x ∩ E) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h.1 _)
  refine (bound.trans test).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h.2 x live) nn]

theorem conditional.success (h : conditional W P Q) {x : Ω} {E : Set Ω}
    (mE : MeasurableSet E)
    (test : 3/4 * Q.real (W.atPoint x) ≤ Q.real (W.atPoint x ∩ E)) :
    1/2 * P.real (W.atPoint x) ≤ P.real (W.atPoint x ∩ E) := by
  have bad : Q.real (W.atPoint x ∩ Eᶜ) ≤ (1/2)/2 * Q.real (W.atPoint x) := by
    linarith only [test,cut_mass Q (W.meas x) mE]
  linarith only [h.error (by norm_num) bad,cut_mass P (W.meas x) mE]

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! The same word restriction works for all subsequent scales.
The lower mass cutoff follows from counting finite words. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {P Q : Measure (Path A)} [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    {S U B : Set (Path A)} {n : ℕ} {η : ℝ}

def exponent (A : Type*) [Fintype A] := Fintype.card A + 1

theorem trim_words (mS : MeasurableSet S) (pos : 0 < η) (low : η ≤ 1/2)
    (high : 2 ≤ (2:ℝ)^n * η)
    (eq : ∀ x, P.real ((words A n).atPoint x) = Q.real ((words A n).atPoint x))
    (few : Q.real Sᶜ ≤ η*η) (read : Reverse.reads n U) (small : P.real Uᶜ ≤ η) :
    ∃ B, B ⊆ U ∧ B ⊆ good (words A n) Q S η ∧ closedOn (words A n) B ∧
      P.real Bᶜ ≤ 3*η ∧
      floorMass ((Q.restrict S).restrict B) (words A n) (exponent A*(n+1)) := by
  let W := words A n
  let R := Q.restrict S
  let G := good W Q S η
  let T := Levels.retained R W (exponent A*n)
  have u : closedOn W U := fun x hx y hy => (read y x hy).mpr hx
  have g : closedOn W G := good_closed _ _ _ _
  have t : closedOn W T := by
    intro x hx y hy
    rw [show T = Levels.retained R W (exponent A*n) from rfl,Levels.retained,mem_setOf_eq,W.stable hy]
    exact hx
  have cost : P.real Gᶜ ≤ η := by
    rw [g.compl.same eq]
    exact le_of_mul_le_mul_left ((few_bad W Q S η mS).trans few) pos
  have cheap : R.real Tᶜ ≤ η/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
    exact (word_leakage R n).trans (by linarith only [high])
  have sub : P.real (Tᶜ ∩ G) ≤ η/2 + η*η := by
    rw [(t.compl.inter g).same eq]
    have a := cut_mass Q t.compl.meas mS
    rw [←restricted Q S t.compl.meas] at a
    refine (measureReal_mono inter_subset_left).trans (a.symm.le.trans ?_)
    exact add_le_add cheap ((measureReal_mono inter_subset_right).trans few)
  let B := U ∩ G ∩ T
  have closed : closedOn W B := (u.inter g).inter t
  refine ⟨B,fun _ h => h.1.1,fun _ h => h.1.2,closed,?_,?_⟩
  · have incl : Bᶜ ⊆ (Uᶜ ∪ Gᶜ) ∪ (Tᶜ ∩ G) := by unfold B; grind
    refine (measureReal_mono incl).trans ((measureReal_union_le _ _).trans ?_)
    have a := (measureReal_union_le _ _).trans (add_le_add small cost)
    linarith only [a,sub,mul_le_mul_of_nonneg_left low pos.le]
  intro x live
  change 0 < (R.restrict B).real (W.atPoint x) at live
  change 1 ≤ _ * (R.restrict B).real (W.atPoint x)
  rw [closed.mass] at live ⊢
  split at live
  · rename_i hx
    rw [if_pos hx]
    have ge : 1 ≤ (2:ℝ)^(exponent A*n) * R.real (W.atPoint x) := hx.2
    exact ge.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left _ n.le_succ))
        measureReal_nonneg)
  exact (lt_irrefl _ live).elim

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! On the independent test law require a slack margin. These are
the only estimates needed from the packet geometry. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {Ω : Type*} [MeasurableSpace Ω] {W O : Cells Ω} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {B : Set Ω} {a : ℝ} {near far : Ω → Ω → Prop}

def testing (Q : Measure Ω) (W O : Cells Ω) (B : Set Ω) (a : ℝ) (near far : Ω → Ω → Prop) :=
  ∀ S : Finset Ω, (↑S : Set Ω) ⊆ B → (S.card:ℝ) * tolerance a ≤ 1 →
  ∀ x ∈ S, ∃ E : Set Ω, ∃ mE : MeasurableSet E, O.refines (flag E mE) ∧
    (∀ z ∈ B, near x z → 3/4 * Q.real (W.atPoint z) ≤ Q.real (W.atPoint z ∩ E)) ∧
    (∀ y ∈ S, Rare.apart near far x y → ∀ z ∈ B, near y z →
      Q.real (W.atPoint z ∩ E) ≤ tolerance (a+a)/2 * Q.real (W.atPoint z))

theorem testing.transfer (cond : conditional W P Q) (h : testing Q W O B a near far) :
    Rare.packets P W O B a near far := by
  intro S sub few x hx
  obtain ⟨E,mE,test,yes,no⟩ := h S sub few x hx
  exact ⟨E,mE,test,fun z hz hit => cond.success mE (yes z hz hit),
    fun y hy diff z hz hit => cond.error (tolerance_pos _).le (no y hy diff z hz hit)⟩

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! Build the sample before selecting any testing scale. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {P Q : Measure (Path A)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {U : Set (Path A)} {n : ℕ} {D η : ℝ}

structure Trimmed (P Q : Measure (Path A)) (n : ℕ) (U : Set (Path A)) (D η : ℝ) where
  keep : Measure (Path A)
  law : Measure (Path A)
  [keepFinite : IsFiniteMeasure keep]
  [lawFinite : IsFiniteMeasure law]
  sub : keep ≤ P
  cover : covers (words A n) keep law
  density : Dominates P law D
  small : law.real univ ≤ 1
  mass : floorMass law (words A n) (exponent A*(n+1))
  loss : (P-keep).real univ ≤ 4*η
  inside : law Uᶜ = 0
  test : conditional (words A n) law Q

attribute [instance] Trimmed.keepFinite Trimmed.lawFinite

theorem sample (pos : 0 < η) (low : η ≤ 1/2) (nn : 0 ≤ D)
    (high : 2 ≤ (2:ℝ)^n * η)
    (eq : ∀ x, P.real ((words A n).atPoint x) = Q.real ((words A n).atPoint x))
    (bound : ∀ E, MeasurableSet E → Q.real E ≤ D * P.real E + η*η/2)
    (read : Reverse.reads n U) (small : P.real Uᶜ ≤ η) :
    Nonempty (Trimmed P Q n U (2*D) η) := by
  obtain ⟨S,mS,few,dom⟩ := trim nn bound
  rw [show (2:ℝ) * (η*η/2) = η*η by ring] at few
  obtain ⟨B,sub,ok,closed,cost,mass⟩ := trim_words mS pos low high eq few read small
  obtain ⟨μ,le,flags,lost⟩ := preserve mS pos (low.trans (by norm_num)) eq closed ok cost
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le P le
  have valid := consent mS low closed ok
  refine ⟨⟨μ,_,le,flags,?_,?_,mass,lost,?_,valid⟩⟩
  · intro E mE
    rw [restricted _ _ mE]
    exact (measureReal_mono inter_subset_left).trans (dom E mE)
  · exact (show ((Q.restrict S).restrict B).real univ ≤ Q.real univ from
      ENNReal.toReal_mono (measure_ne_top _ _) (valid.1 _)).trans_eq probReal_univ
  rw [Measure.restrict_apply' closed.meas]
  have e : Uᶜ ∩ B = ∅ := eq_empty_of_forall_notMem fun _ h => h.1 (sub h.2)
  rw [e,measure_empty]

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! The packet proof uses only the independent law and the
common counts, fixed rotation and natural translation cell. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def base (s : A → RatioMark K) (c : A → Space K) (V F : Plane K) (n : ℕ) :=
  Record.common s F (Natural.word s (offsets c V) n) n

def localTest (Q : Measure (Path A)) (O : Cells (Path A)) (s : A → RatioMark K)
    (c : A → Space K) (V F : Plane K) (n j L : ℕ) (κ : ℝ) :=
  let Y := Mesh.readings s c (Record.moving V F) n
  let X := Record.fixed s c F n
  ∀ B : Set (Path A), Weave.cluster (base s c V F n) Y X j B →
    testing Q (words A n) O B (κ*L)
      (fun x y => y ∈ B ∧ Weave.close Y X (j+L/2) x y)
      (far s c (Record.moving V F) n j (κ * L))

def maxLength (A K : Type*) [Fintype A] [Fintype K] (M n : ℕ) :=
  Levels.window (Levels.order A K K (exponent A)) M n

def allTests (Q : Measure (Path A)) (O : Cells (Path A)) (s : A → RatioMark K)
    (c : A → Space K) (V F : Plane K) (n o M : ℕ) (κ low : ℝ) :=
  ∀ j ≥ o, ∀ L : ℕ, Even L → M * low < L → L ≤ maxLength A K M n →
    localTest Q O s c V F n j L κ

variable {Q P : Measure (Path A)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {O : Cells (Path A)} {n o M : ℕ} {κ low : ℝ}

theorem allTests.transfer (cond : conditional (words A n) P Q)
    (t : allTests Q O s c V F n o M κ low) :
    Weave.Data.localTests P O (base s c V F n) s c (Record.moving V F)
      (Record.fixed s c F n) n o (exponent A) M κ low := by
  intro j high L evenL big cap B hB _
  exact (t j high L evenL big cap B hB).transfer cond

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! Convert a trimmed sample and the reverse cover on its support
into an admissible record. The only initial cost is refinement. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def observed (V : Plane K) (Q : Measure (Path A)) (F : Plane K)
    (n o g M : ℕ) (κ low : ℝ) :=
  ∃ R, allTests Q (((sourcePoint r (normalized norm V)).read R).pair (gap A n g))
    s c V F n o M κ low

variable {U : Set (Path A)} {Q : Measure (Path A)} [IsProbabilityMeasure Q]
    {n o M : ℕ} {D η κ low δ ε : ℝ} {g : ℕ → ℕ}

theorem witness (u : Trimmed p.law Q n U D η)
    (report : observed r norm V Q F n o (g n) M κ low)
    (fee : Record.refinementCost K o ≤ ε*n)
    (lost : 4*η*|Real.log (Fintype.card A)/Real.log 2| ≤ ε)
    (cover : ∀ Z : Cells (Path A), ∃ B,
        Annulus.events (words A n) B ∧
        Annulus.retained u.law (words A n) (Record.common s F Z n)
          (Mesh.readings s c (Record.moving V F) n) (Record.fixed s c F n) o B ∧
        Annulus.expense u.law B (δ*n)) :
    ∃ q : Record.Sample r norm p V F g D (exponent A) M κ low n,
      q.cost ≤ ε*n ∧ q.lost ≤ ε ∧ q.H ≤ δ*n := by
  obtain ⟨R,test⟩ := report
  let Z := Natural.word s (offsets c V) n
  have rz : (words A n).refines Z := by
    intro x y hy
    unfold Z
    rw [Natural.word_at]
    exact Natural.depends _ _ _ hy
  obtain ⟨B,events,screen,budget⟩ := cover Z
  let q : Record.Sample r norm p V F g D (exponent A) M κ low n :=
    ⟨u.keep,u.law,u.sub,u.cover,u.density,u.small,u.mass,_,⟨R,fun _ => Subset.rfl⟩,
      Z,rz,o,B,δ*n,events,screen,budget,test.transfer u.test⟩
  refine ⟨q,?_,?_,le_rfl⟩
  · change entropy u.law univ Z Z + Record.refinementCost K o ≤ ε*n
    have self : Z.refines Z := fun _ => Subset.rfl
    simpa only [entropy,score,absorbed self,sub_self,integral_zero,zero_add] using fee
  change (p.law-u.keep).real univ * _ ≤ ε
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) measureReal_nonneg).trans
    ((mul_le_mul_of_nonneg_right u.loss (abs_nonneg _)).trans lost)

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! A schedule of tests at all sufficiently large lengths works
for all preliminary block sizes. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def admissible (p : Process A) (Q : ℕ → Measure (Path A)) :=
  ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    ∀ E, MeasurableSet E → (Q n).real E ≤ D * p.law.real E + η

def target (p : Process A) (Q : ℕ → Measure (Path A)) :=
  ∀ n x, p.law.real ((words A n).atPoint x) = (Q n).real ((words A n).atPoint x)

def scheme (V F : Plane K) :=
  ∃ (Q : ℕ → Measure (Path A)) (g o : ℕ → ℕ) (M : ℕ) (κ low : ℝ),
    (∀ n, IsProbabilityMeasure (Q n)) ∧ admissible p Q ∧ target p Q ∧
    Information.Short g ∧ Information.Short o ∧ Tendsto o atTop atTop ∧
    0 < M ∧ Even M ∧ 0 < κ ∧ 16 ≤ κ * M ∧ 32 ≤ low ∧
    ∀ᶠ n : ℕ in atTop, observed r norm V (Q n) F n (o n) (g n) M κ low

theorem margin {ε : ℝ} (pos : 0 < ε) (c : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 4*η*|c| ≤ ε := by
  have h : 0 < 4*(|c|+1) := by positivity
  let η := min (1/2) (ε/(4*(|c|+1)))
  have live : 0 < η := lt_min (by norm_num) (div_pos pos h)
  refine ⟨η,live,min_le_left _ _,?_⟩
  linarith only [live,(le_div_iff₀ h).mp (show η ≤ ε/(4*(|c|+1)) from min_le_right _ _)]

theorem fee (K : Type*) [Fintype K] {o : ℕ → ℕ} (small : Information.Short o)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, Record.refinementCost K (o n) ≤ ε*n := by
  filter_upwards [(small.plus (Record.reserve K)).charge (Record.multiplier K) pos] with n hn
  rw [Record.refinementCost,Nat.add_comm,mul_comm ε]
  exact hn

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! The genuine law is only used to control the whole observation.
Local tests run entirely on the comparison experiment. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

theorem scheme.records (reverse : Probe.covered s c V F p)
    (h : scheme r norm p V F) : Record.geometric r norm p V F := by
  obtain ⟨Q,g,o,M,κ,low,prob,allowed,eq,sg,so,toTop,pM,even,pκ,many,large,test⟩ := h
  intro ε pos
  obtain ⟨η,live,cheap,lost⟩ := margin pos (Real.log (Fintype.card A)/Real.log 2)
  obtain ⟨U,safe,screen⟩ := reverse η live
  obtain ⟨D,pD,bound⟩ := allowed (η*η/2) (by positivity)
  refine ⟨g,2*D,exponent A,M,κ,low,sg,by positivity,Nat.succ_pos _,pM,even,pκ,many,large,?_⟩
  intro b pb δ pd m
  have hits := toTop.eventually (screen (2*D) (by positivity) δ pd)
  have prices := fee K so pos
  have rich := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    live).eventually (eventually_ge_atTop 2)
  obtain ⟨N,ready⟩ := eventually_atTop.mp
    (hits.and (prices.and (rich.and (test.and (bound.and (eventually_gt_atTop 0))))))
  let t := max m N
  have late : N ≤ t*b := (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ pb)
  obtain ⟨pay,cost,high,ok,le,pt⟩ := ready (t*b) late
  obtain ⟨read,_,small⟩ := safe (t*b)
  obtain ⟨q⟩ := sample live cheap pD.le high (eq (t*b)) le read small
  exact ⟨t,le_max_left _ _,witness r norm p q ok cost lost (pay (t*b) pt q.law q.density q.inside)⟩

end Distribution
end CutOverlaps.Dictionary.MetricCode
end

/-! The remaining task in a strict quotient is now an independent
sampling scheme and a zero-rate fixed component. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Distribution
open Levels
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

theorem entry (contract : ∀ a, (s a).ratio < 1) (hp : p.Positive)
    (l : invariant s L) {b : A → Space K} (into : ∀ i, b i ∈ L)
    {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)
    (span : Probe.full Lᗮ (Natural.code r norm))
    (build : ∀ V, Lᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
      0 < rateOf (normalRotation v) p → strictAbove r norm p V →
      ∃ F, V ≤ F ∧ ∃ f : invariant s F, rateOf (normalRotation f) p = 0 ∧
        scheme r norm p V F) : onSpan l into p := by
  refine Record.span_of_geometric r norm p contract hp l into pos eq ?_
  intro V le v dim rate high
  obtain ⟨T,sub,f,zero,plan⟩ := build V le v dim rate high
  have full : Probe.full V (Natural.code r norm) := by
    unfold Probe.full at span ⊢
    exact top_unique (span.ge.trans (sup_le_sup_right le _))
  exact ⟨T,sub,f,zero,scheme.records r norm p
    (Alignment.cover r norm p hp full v high f sub) plan⟩

end Distribution
end CutOverlaps.Dictionary.MetricCode
end
