import CutOverlaps.RotationCopies
import CutOverlaps.RotationMesh
import CutOverlaps.SignalVector

/-! Remove the extra cell-mass factor from the integrated binary
threshold bound. Both summands use the same pointwise majorant. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    (ν : Measure S) [IsFiniteMeasure ν] {C : Set S} {U V w : S → ℝ}

def testAt (U : S → ℝ) (t : ℝ) := test {x | U x ≤ t}
def combined (U V : S → ℝ) := label (fun x => U x + V x)
def toll (C : Set S) (U V : S → ℝ) (t : ℝ) :=
  entropy ν C (testAt U t) (combined U V)

def controls (w U : S → ℝ) (C : Set S) :=
  ∀ x ∈ C, ∀ y ∈ C, |U x - U y| ≤ w x + w y

theorem bound (h : controls w U C) :
    spread ν C U ≤ 2*ν.real C*(∫ x in C, w x ∂ν) := by
  have a := Narrow.compare ν C U 1 w (fun x hx y hy => by
    rw [one_mul,Real.dist_eq]
    exact h x hx y hy)
  rwa [one_mul] at a

theorem threshold (ind : apart ν C U V) (first : controls w U C) (rest : controls w V C) :
    Integrable (toll ν C U V) ∧
      (∫ t, toll ν C U V t) ≤ 144 * (∫ x in C, w x ∂ν) := by
  rcases (measureReal_nonneg (μ := ν) (s := C)).eq_or_lt with null|live
  · have zero := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp null.symm
    have eq : toll ν C U V = fun _ => 0 := by
      funext t
      exact setIntegral_measure_zero _ zero
    rw [eq,setIntegral_measure_zero _ zero,integral_zero,mul_zero]
    exact ⟨integrable_zero _ _ _,le_rfl⟩
  obtain ⟨ok,area⟩ := Odds.integrated_threshold live ind
  have eq : Odds.testCost ν C U V = fun t => ν.real C * toll ν C U V t := rfl
  rw [eq] at ok area
  constructor
  · have h := ok.const_mul (ν.real C)⁻¹
    simpa only [inv_mul_cancel_left₀ live.ne'] using h
  rw [integral_const_mul] at area
  have left := bound ν first
  have right := bound ν rest
  have pairwise := mul_le_mul left right (spread_nn ν C V) ((spread_nn ν C U).trans left)
  have root := Real.sqrt_le_sqrt pairwise
  rw [Real.sqrt_mul_self ((spread_nn ν C U).trans left)] at root
  apply le_of_mul_le_mul_left _ live
  exact area.trans ((mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ) ≤ 72)).trans_eq
    (by ring))


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! Sum over the known history before choosing a threshold. Thus
the same threshold can be used on all paths after centering. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    (ν : Measure S) [IsFiniteMeasure ν] {C : Set S} {U V w : S → ℝ}

def row (P : Cells S) (U V : S → ℝ) (t : ℝ) :=
  entropy ν univ (testAt U t) (P.pair (combined U V))

theorem row_nn (P : Cells S) (U V : S → ℝ) (t : ℝ) : 0 ≤ row ν P U V t :=
  entropy_nonneg _ MeasurableSet.univ _ _

theorem row_bound {P : Cells S}
    (h : ∀ C ∈ P.parts, apart ν C U V ∧ controls w U C ∧ controls w V C) :
    Integrable (row ν P U V) ∧
      (∫ t, row ν P U V t) ≤ 144 * (∫ x, w x ∂ν) := by
  have eq : row ν P U V = fun t => ∑ C ∈ P.parts, toll ν C U V t :=
    funext fun _ => Decision.entropy_rows _ _ _ _
  have one (C) (hc : C ∈ P.parts) :=
    threshold ν (h C hc).1 (h C hc).2.1 (h C hc).2.2
  have ok (C) (hc : C ∈ P.parts) := (one C hc).1
  rw [eq]
  refine ⟨integrable_finset_sum _ ok,?_⟩
  rw [integral_finset_sum _ ok,←setIntegral_univ (μ := ν) (f := w),
    P.integral_sum ν MeasurableSet.univ Integrable.of_finite,Finset.mul_sum]
  exact Finset.sum_le_sum fun C hc => by rw [univ_inter]; exact (one C hc).2


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! A tuple-history cell remains a product event. The signed scalar
on one slot is independent of the sum on the remaining slots. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


variable {Ω : Type*} [MeasurableSpace Ω] (p : Law Ω) (k : ℕ)
    {P Q R : Cells Ω} {w u : Ω → ℝ}
    {C : Set (Paths p k)}

def slot (u : Ω → ℝ) (i : Fin k) (x : Paths p k) := u (path p k x i)

def partialSum (u : Ω → ℝ) (I : Finset (Fin k)) (x : Paths p k) :=
  ∑ i ∈ I, slot p k u i x

def other (u : Ω → ℝ) (i : Fin k) :=
  partialSum p k u (Finset.univ.erase i)

def totalWeight (w : Ω → ℝ) := partialSum p k w Finset.univ

def variation (P : Cells Ω) (w u : Ω → ℝ) :=
  ∀ x, ∀ y ∈ P.atPoint x, |u x - u y| ≤ w x + w y

theorem separate (hc : C ∈ (history p k P).parts) (u : Ω → ℝ) (i : Fin k) :
    apart (joint p k) C (slot p k u i) (other p k u i) := by
  apply Narrow.factor (fun _ : Fin k => p) (Copies.rectangle p k hc) i
  · intro x y
    simp [slot,path,Narrow.replace]
  intro x y
  unfold other partialSum
  exact Finset.sum_congr rfl fun j hj => by
    simp [slot,path,Narrow.replace,(Finset.mem_erase.mp hj).1]

theorem partial_bounds (hc : C ∈ (history p k P).parts)
    (nn : ∀ z, 0 ≤ w z) (v : variation P w u) (I : Finset (Fin k)) :
    controls (totalWeight p k w) (partialSum p k u I) C := by
  intro x hx y hy
  have inside := (Copies.mem p k P x y).mp
    (show y ∈ (history p k P).atPoint x by rw [(history p k P).eq_of_mem hc hx]; exact hy)
  rw [partialSum,partialSum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, (slot p k w i x + slot p k w i y) :=
      Finset.sum_le_sum fun i _ => v _ _ (inside i)
    _ ≤ ∑ i, (slot p k w i x + slot p k w i y) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => add_nonneg (nn _) (nn _))
    _ = _ := Finset.sum_add_distrib

theorem slot_bounds (hc : C ∈ (history p k P).parts)
    (nn : ∀ z, 0 ≤ w z) (v : variation P w u) (i : Fin k) :
    apart (joint p k) C (slot p k u i) (other p k u i) ∧
    controls (totalWeight p k w) (slot p k u i) C ∧
    controls (totalWeight p k w) (other p k u i) C := by
  refine ⟨separate p k hc u i,?_,partial_bounds p k hc nn v _⟩
  have eq : partialSum p k u {i} = slot p k u i := by
    funext x
    simp only [partialSum,Finset.sum_singleton]
  rw [←eq]
  exact partial_bounds p k hc nn v _

omit [MeasurableSpace Ω] in
theorem total_integral (w : Ω → ℝ) :
    (∫ x, totalWeight p k w x ∂joint p k) = k * (∫ j, w (p.value j) ∂p.mass) := by
  unfold totalWeight partialSum slot
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [marginal]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! Charge the same scalar cut over all copies, not one selected
cut per slot. The quadratic dependence on k is harmless here. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


variable {Ω : Type*} [MeasurableSpace Ω] (p : Law Ω) (k : ℕ)
    {P Q R : Cells Ω} {w u : Ω → ℝ}
    {C : Set (Paths p k)}

def slotRow (P : Cells Ω) (u : Ω → ℝ) (i : Fin k) :=
  row (joint p k) (history p k P) (slot p k u i) (other p k u i)

def batch (P : Cells Ω) (u : Ω → ℝ) (t : ℝ) := ∑ i, slotRow p k P u i t

theorem batch_nn (P : Cells Ω) (u : Ω → ℝ) (t : ℝ) : 0 ≤ batch p k P u t :=
  Finset.sum_nonneg fun _ _ => row_nn _ _ _ _ _

def factorK (k : ℕ) := 144 * (k:ℝ)^2

theorem batch_bound (nn : ∀ z, 0 ≤ w z) (v : variation P w u) :
    Integrable (batch p k P u) ∧
      (∫ t, batch p k P u t) ≤ factorK k * (∫ j, w (p.value j) ∂p.mass) := by
  have one (i : Fin k) := row_bound (joint p k)
    (fun _ hc => slot_bounds p k (P := P) hc nn v i)
  have ok (i : Fin k) : Integrable (slotRow p k P u i) := (one i).1
  unfold batch
  refine ⟨integrable_finset_sum _ (fun i _ => ok i),?_⟩
  rw [integral_finset_sum _ (fun i _ => ok i)]
  calc
    _ ≤ ∑ _i : Fin k, 144 * (∫ x, totalWeight p k w x ∂joint p k) :=
      Finset.sum_le_sum fun i _ => (one i).2
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,total_integral,factorK]
      ring


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! There is one common good threshold for every path, every
root and every copy. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W R : Cells Ω) (k : ℕ)
    {P Q : Cells Ω} {w u : Ω → ℝ}

def cost (P : Cells Ω) (u : Ω → ℝ) (t : ℝ) :=
  ∑ a : Root μ R, μ.real (Copies.base μ R a) * batch (Copies.law μ W R a) k P u t

theorem cost_nn (P : Cells Ω) (u : Ω → ℝ) (t : ℝ) : 0 ≤ cost μ W R k P u t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (batch_nn _ _ _ _ _)

theorem integrated (h : W.Known w) (nn : ∀ z, 0 ≤ w z) (v : variation P w u) :
    Integrable (cost μ W R k P u) ∧
      (∫ t, cost μ W R k P u t) ≤ factorK k * (∫ z, w z ∂μ) := by
  have one (a : Root μ R) := batch_bound (Copies.law μ W R a) k nn v
  have ok (a : Root μ R) := (one a).1.const_mul (μ.real (Copies.base μ R a))
  unfold cost
  refine ⟨integrable_finset_sum _ (fun a _ => ok a),?_⟩
  rw [integral_finset_sum _ (fun a _ => ok a),←sum_mean μ W R h,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [integral_const_mul,mul_left_comm (factorK k)]
  exact mul_le_mul_of_nonneg_left (one a).2 measureReal_nonneg

theorem good (h : W.Known w) (nn : ∀ z, 0 ≤ w z) (v : variation P w u) (a : ℝ) :
    ∃ t ∈ Icc a (a+1/8), cost μ W R k P u t ≤
      8 * factorK k * (∫ z, w z ∂μ) := by
  obtain ⟨ok,area⟩ := integrated μ W R k h nn v
  obtain ⟨t,ht,price⟩ := Odds.window _ (cost_nn μ W R k P u) ok a (1/8) (by norm_num)
  exact ⟨t,ht,by linarith only [area,price]⟩


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! Center at a deterministic representative of the current
history. The common thresholds operate in the same window at
every node and the cost uses the same majorant as a moving step. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω]
    {P Q R W : Cells Ω} (X : J → Ω → ℝ) {w : Ω → ℝ} {ℓ : ℕ}

def anchor (P : Cells Ω) (x : Ω) := Classical.choose (show (P.atPoint x).Nonempty from ⟨x,P.mem x⟩)

theorem anchor_mem (P : Cells Ω) (x : Ω) : anchor P x ∈ P.atPoint x :=
  Classical.choose_spec (show (P.atPoint x).Nonempty from ⟨x,P.mem x⟩)

theorem anchor_eq {x y : Ω} (hy : y ∈ P.atPoint x) : anchor P y = anchor P x := by
  unfold anchor
  simp only [P.stable hy]

def centered (P : Cells Ω) (ℓ : ℕ) (j : J) (x : Ω) :=
  scaled X ℓ j x - scaled X ℓ j (anchor P x)

theorem known (read : ∀ j, W.Known (X j)) (prev : W.refines P)
    (ℓ : ℕ) (j : J) : W.Known (centered X P ℓ j) := by
  intro z y hy
  rw [centered,centered,anchor_eq (prev z hy)]
  simp only [scaled,read j z y hy]

theorem location (size : fine X P ℓ) (j : J) (x : Ω) :
    centered X P ℓ j x ∈ Icc (-1) (-1+2) := by
  have h : |centered X P ℓ j x| ≤ 1 := by
    rw [centered,difference]
    exact size _ _ (anchor_mem P x) j
  rw [show (-1:ℝ)+2 = 1 by norm_num]
  exact abs_le.mp h

theorem center_diff {x y : Ω} (hy : y ∈ P.atPoint x) (ℓ : ℕ) (j : J) :
    |centered X P ℓ j x - centered X P ℓ j y| = 4^ℓ * |X j x - X j y| := by
  rw [centered,centered,anchor_eq hy,sub_sub_sub_cancel_right,difference]

theorem center_bound (size : fine X P ℓ) (weight : controlled X P ℓ w) (j : J) :
    variation P w (centered X P ℓ j) := by
  intro x y hy
  rw [center_diff X hy]
  refine le_trans ?_ (weight x y hy j)
  exact Real.le_sqrt_of_sq_le (by
    have nn : 0 ≤ (4:ℝ)^ℓ * |X j x - X j y| := by positivity
    rw [pow_two]
    exact mul_le_of_le_one_right nn (size x y hy j))

theorem shrink {θ : J → Fin 16 → ℝ} (size : fine X P ℓ) (ok : ∀ j, legal (-1) (θ j))
    (prev : Q.refines P)
    (read : ∀ x y, y ∈ Q.atPoint x →
      answer (centered X P ℓ) θ y = answer (centered X P ℓ) θ x) :
    fine X Q (ℓ+1) := by
  intro x y hy j
  have h := (ok j).width (location X size j x) (location X size j y)
    (fun a => congrFun (read x y hy).symm (j,a))
  rw [center_diff X (prev x hy)] at h
  rw [pow_succ]
  linarith only [h]


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! The sum of the centered coordinates is already known when
the raw sum and the tuple histories are given. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω] (p : Law Ω) (k : ℕ)
    (P : Cells Ω) (X : J → Ω → ℝ) (ℓ : ℕ)
    (θ : J → Fin 16 → ℝ) {Q : Cells Ω}

def state := (history p k P).pair (side p k X)

theorem decompose (j : J) (i : Fin k) (x : Paths p k) :
    slot p k (centered X P ℓ j) i x + other p k (centered X P ℓ j) i x =
      4^ℓ * summed p k X x j -
        ∑ a, scaled X ℓ j (anchor P (path p k x a)) := by
  unfold other partialSum
  rw [Finset.add_sum_erase _ (fun a => slot p k (centered X P ℓ j) a x) (Finset.mem_univ i)]
  unfold summed
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  rfl

theorem state_reads (j : J) (i : Fin k) :
    (state p k P X).refines ((history p k P).pair
      (combined (slot p k (centered X P ℓ j) i) (other p k (centered X P ℓ j) i))) := by
  intro x y hy
  have same : summed p k X y = summed p k X x := hy.2
  refine ⟨hy.1,?_⟩
  change slot p k _ i y + other p k _ i y = slot p k _ i x + other p k _ i x
  rw [decompose,decompose,same]
  apply congrArg (4^ℓ * summed p k X x j - ·)
  exact Finset.sum_congr rfl fun a _ => by
    rw [anchor_eq ((Copies.mem p k P x y).mp hy.1 a)]

def query (a : J × Fin 16 × Fin k) :=
  testAt (slot p k (centered X P ℓ a.1) a.2.2) (θ a.1 a.2.1)

theorem bit_eq {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {u : S → ℝ} {x y : S} {t : ℝ} (hy : y ∈ (testAt u t).atPoint x) :
    flagAt (u y) t = flagAt (u x) t := by
  by_cases hx : u x ≤ t
  · have eq : u y ≤ t := by simpa only [testAt,test,flag,mem_setOf_eq,hx,if_true] using hy
    simp [flagAt,eq,hx]
  have ne : ¬ u y ≤ t := by
    simpa only [testAt,test,flag,mem_setOf_eq,hx,if_false,mem_compl_iff] using hy
  simp [flagAt,ne,hx]

theorem joint_read (cut : ∀ x y, y ∈ P.atPoint x →
    answer (centered X P ℓ) θ y = answer (centered X P ℓ) θ x → y ∈ Q.atPoint x)
    (x y : Paths p k) (hy : y ∈ (state p k P X).atPoint x)
    (all : ∀ a, y ∈ (query p k P X ℓ θ a).atPoint x) :
    y ∈ (history p k Q).atPoint x := by
  rw [Copies.mem]
  intro i
  refine cut _ _ ((Copies.mem p k P x y).mp hy.1 i) ?_
  funext a
  exact bit_eq (u := slot p k (centered X P ℓ a.1) i) (x := x) (y := y) (all (a.1,a.2,i))


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! Subadditivity of the tuple answer conditional on its history and
the fixed sum. An empty set of fixed coordinates is allowed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω] (p : Law Ω) (k : ℕ)
    (P : Cells Ω) (X : J → Ω → ℝ) (ℓ : ℕ)
    (θ : J → Fin 16 → ℝ) {Q : Cells Ω}

theorem subadditive {S I : Type*} [MeasurableSpace S] [Fintype I]
    (ν : Measure S) [IsFiniteMeasure ν] (Y Z : Cells S) (O : I → Cells S)
    (read : ∀ x y, y ∈ Z.atPoint x → (∀ i, y ∈ (O i).atPoint x) → y ∈ Y.atPoint x) :
    entropy ν univ Y Z ≤ ∑ i, entropy ν univ (O i) Z := by
  obtain ⟨V,h,cost⟩ := Signal.bundle ν O Z Finset.univ
  have r : (Z.pair V).refines Y := by
    intro x y hy
    exact read x y hy.1 (fun i => (h x y).mp hy.2 i (Finset.mem_univ _))
  have zero : entropy ν univ Y (Z.pair V) = 0 := by
    simp only [entropy,score,absorbed r,sub_self,integral_zero]
  have e := balance ν univ Y Z V
  linarith only [e,zero,cost,entropy_nonneg ν MeasurableSet.univ V (Z.pair Y)]

variable [Fintype J]

theorem vector_bound (cut : ∀ x y, y ∈ P.atPoint x →
    answer (centered X P ℓ) θ y = answer (centered X P ℓ) θ x → y ∈ Q.atPoint x) :
    entropy (joint p k) univ (history p k Q) (state p k P X) ≤
      ∑ j, ∑ a, batch p k P (centered X P ℓ j) (θ j a) := by
  refine (subadditive _ _ _ _ (joint_read p k P X ℓ θ cut)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold batch
  exact Finset.sum_le_sum fun i _ =>
    entropy_mono _ MeasurableSet.univ _ (state_reads p k P X ℓ j i)


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! Average over the previous root labels before selecting the
common cuts. No constants depend on the number of histories. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (W R : Cells Ω) (k : ℕ) (P : Cells Ω) (X : J → Ω → ℝ)
    {ℓ : ℕ} {w : Ω → ℝ} {Q : Cells Ω}

theorem all_roots {θ : J → Fin 16 → ℝ} (cut : ∀ x y, y ∈ P.atPoint x →
    answer (centered X P ℓ) θ y = answer (centered X P ℓ) θ x → y ∈ Q.atPoint x) :
    givenSum μ W R k X P Q ≤
      ∑ j, ∑ b, cost μ W R k P (centered X P ℓ j) (θ j b) := by
  calc
    _ ≤ ∑ a : Root μ R, μ.real (Copies.base μ R a) *
        ∑ j, ∑ b, batch (Copies.law μ W R a) k P (centered X P ℓ j) (θ j b) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (vector_bound (Copies.law μ W R a) k P X ℓ θ cut) measureReal_nonneg
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

def coefficient (J : Type*) [Fintype J] (k : ℕ) :=
  (Fintype.card J : ℝ) * (16 * (8 * factorK k))

theorem choose_all (h : W.Known w) (nn : ∀ z, 0 ≤ w z)
    (size : fine X P ℓ) (weight : controlled X P ℓ w) :
    ∃ θ : J → Fin 16 → ℝ, (∀ j, legal (-1) (θ j)) ∧
      (∑ j, ∑ b, cost μ W R k P (centered X P ℓ j) (θ j b)) ≤
        coefficient J k * (∫ z, w z ∂μ) := by
  have one (j : J) (b : Fin 16) :=
    good μ W R k h nn (center_bound X size weight j) (Mesh.start (-1) b)
  choose θ spot price using one
  refine ⟨θ,spot,?_⟩
  calc
    _ ≤ ∑ _j : J, ∑ _b : Fin 16, 8 * factorK k * (∫ z, w z ∂μ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => price j b
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,coefficient]
      push_cast
      ring


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! One complete fixed step. All sample-space hypotheses have
been eliminated, leaving the same geometric estimates used for
the moving directions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (W R : Cells Ω) (k : ℕ) (P : Cells Ω) (X : J → Ω → ℝ)
    {ℓ : ℕ} {w : Ω → ℝ} {Q : Cells Ω}

structure Receipt (Q : Cells Ω) (ℓ : ℕ) (w : Ω → ℝ) : Prop where
  nest : Q.refines P
  read : W.refines Q
  width : Lists Q P (breadth J)
  next : fine X Q (ℓ+1)
  paid : k * entropy μ univ Q P + potential μ W R k X Q ≤
    potential μ W R k X P + coefficient J k * (∫ z, w z ∂μ)

theorem choose_fixed (read : ∀ j, W.Known (X j)) (prev : W.refines P)
    (start : P.refines R) (h : W.Known w) (nn : ∀ z, 0 ≤ w z)
    (size : fine X P ℓ) (weight : controlled X P ℓ w) :
    ∃ Q, Receipt μ W R k P X Q ℓ w := by
  obtain ⟨θ,legal,cap⟩ := choose_all μ W R k P X h nn size weight
  let f := answer (centered X P ℓ) θ
  have reads := answer_follows _ θ (known X read prev ℓ)
  let Q := labelled P f reads
  have nest : Q.refines P := labelled_refines _ _ _
  have word : W.refines Q := labelled_by _ _ _ prev
  refine ⟨Q,nest,word,labelled_list P f reads,?_,?_⟩
  · exact shrink X size legal nest (fun _ _ hy => hy.2)
  rw [potential_step μ W R k X word nest start]
  have cut : ∀ x y, y ∈ P.atPoint x → f y = f x → y ∈ Q.atPoint x :=
    fun _ _ hy same => ⟨hy,same⟩
  exact add_le_add le_rfl ((all_roots μ W R k P X (θ := θ) (ℓ := ℓ) cut).trans cap)


end Fixed
end CutOverlaps.Dictionary.MetricCode
end

/-! All fixed steps together. Intervening moving refinements
can only reduce the remaining entropy of the sum. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Copies Narrow
namespace Fixed


open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (W R : Cells Ω) (k : ℕ) (P : Cells Ω) (X : J → Ω → ℝ)
    {ℓ : ℕ} {w : Ω → ℝ} {Q : Cells Ω}

theorem total_cost {I : Type*} [Fintype I] (code : coded R X I)
    (B M : ℕ → Cells Ω) (w : ℕ → Ω → ℝ) (offset d : ℕ)
    (move : ∀ i < d, (M i).refines (B i))
    (pay : ∀ i < d, Receipt μ W R k (M i) X (B (i+1)) (offset+i) (w i)) :
    k * (∑ i ∈ Finset.range d, entropy μ univ (B (i+1)) (M i)) ≤
      μ.real univ * ((Fintype.card I:ℝ) * (Real.log (k+1) / Real.log 2)) +
        coefficient J k * (∑ i ∈ Finset.range d, ∫ z, w i z ∂μ) := by
  let V := fun i => potential μ W R k X (B i)
  have row (i) (hi : i ∈ Finset.range d) :
      k * entropy μ univ (B (i+1)) (M i) ≤
        V i - V (i+1) + coefficient J k * (∫ z, w i z ∂μ) := by
    have h := Finset.mem_range.mp hi
    have le := potential_mono μ W R k X (move i h)
    unfold V
    linarith only [le,(pay i h).paid]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum row).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_range_sub',←Finset.mul_sum]
  exact add_le_add (sub_le_self _ (potential_nn μ W R k X (B d)) |>.trans
    (potential_le μ W R k X code (B 0))) le_rfl


end Fixed
end CutOverlaps.Dictionary.MetricCode
end
