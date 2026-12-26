import CutOverlaps.CompanionBlocks
import MobiusOverlaps.Positivity

/-! A mixture indexed by the two pending strings. The exterior law does not depend on the cut. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [MeasurableSpace A] [MeasurableSpace B]

structure Wall (p : Model A B) where
  L : Measure (Ray A B)
  R : Measure (Ray A B)
  left : IsProbabilityMeasure L
  right : IsProbabilityMeasure R
  back : Repeats p List.reverse L
  front : Repeats p id R

attribute [instance] Wall.left Wall.right

theorem exists_wall [Countable A] [Countable B] (p : Model A B) : Nonempty (Wall p) := by
  obtain ⟨L,a,b⟩ := outer_exists p List.reverse
  obtain ⟨R,c,d⟩ := outer_exists p id
  exact ⟨L,R,a,c,b,d⟩

namespace Wall

variable {p : Model A B} (w : Wall p)

abbrev exterior := w.L.prod w.R

def slice (i : List A × List A) : Measure (Path (A ⊕ B)) :=
  w.exterior.map (atCut i)

instance slice_prob (i : List A × List A) : IsProbabilityMeasure (w.slice i) :=
  Measure.isProbabilityMeasure_map (atCut_measurable i).aemeasurable

def law : Measure (Path (A ⊕ B)) := mix p.split w.slice

instance law_prob [Countable A] : IsProbabilityMeasure w.law :=
  mix_prob p.split_total w.slice

theorem advance (u v : List A) (a : A) :
    (w.slice (u,a::v)).map (shift 1) = w.slice (u ++ [a],v) := by
  rw [slice,slice,Measure.map_map (measurable_shift _) (atCut_measurable _)]
  exact congrArg (fun f => w.exterior.map f) (funext (move_bit u v a))

theorem shifted (u v : List A) (b : B) :
    ((w.L.prod (w.R.map (outerStep id (b,v)))).map (atCut (u,[]))).map (shift 1) =
      ((w.L.map (outerStep List.reverse (b,u))).prod w.R).map (atCut ([],v)) := by
  have left : w.L.prod (w.R.map (outerStep id (b,v))) =
      w.exterior.map (Prod.map id (outerStep id (b,v))) := by
    rw [← Measure.map_prod_map w.L w.R measurable_id (outerStep_measurable _ _),Measure.map_id]
  have right : (w.L.map (outerStep List.reverse (b,u))).prod w.R =
      w.exterior.map (Prod.map (outerStep List.reverse (b,u)) id) := by
    rw [← Measure.map_prod_map w.L w.R (outerStep_measurable _ _) measurable_id,Measure.map_id]
  rw [left,right,Measure.map_map (measurable_shift _) (atCut_measurable _),
    Measure.map_map ((measurable_shift _).comp (atCut_measurable _))
      (measurable_id.prodMap (outerStep_measurable _ _)),
    Measure.map_map (atCut_measurable _) ((outerStep_measurable _ _).prodMap measurable_id)]
  exact congrArg (fun f => w.exterior.map f) (funext (move_marker u v b))

end Wall
end CutOverlaps.Renewal
end

/-! Stationarity at a marker follows by exchanging a complete block with the first block of the future. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]
namespace Wall
variable {p : Model A B} (w : Wall p)

omit [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B] in
theorem exchange (p : Model A B) (f : List A → List A → B → ℝ≥0∞) :
    (∑' u, p.part u * ∑' j : B × List A, p.draw j * f u j.2 j.1) =
      ∑' v, p.part v * ∑' j : B × List A, p.draw j * f j.2 v j.1 := by
  simp_rw [ENNReal.tsum_prod',← ENNReal.tsum_mul_left]
  conv_lhs => rw [ENNReal.tsum_comm]
  conv_rhs => rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v => tsum_congr fun u => ?_
  unfold Model.draw Model.part
  ring

theorem peel_right (u : List A) (E : Set (Path (A ⊕ B))) :
    ((w.slice (u,[])).map (shift 1)) E =
      ∑' j : B × List A, p.draw j *
        (((w.L.map (outerStep List.reverse (j.1,u))).prod w.R).map (atCut ([],j.2))) E := by
  have eq : w.exterior = mix p.draw (fun j => w.L.prod (w.R.map (outerStep id j))) := by
    haveI prob (j : B × List A) : IsProbabilityMeasure (w.R.map (outerStep id j)) :=
      Measure.isProbabilityMeasure_map (outerStep_measurable _ _).aemeasurable
    exact (congrArg (fun ν => w.L.prod ν) w.front).trans (mix_right _ _ _)
  rw [slice,eq,mix_map _ _ (atCut_measurable _),mix_map _ _ (measurable_shift _),mix_apply]
  exact tsum_congr fun j => congrArg (fun ν : Measure _ => p.draw j * ν E) (w.shifted u j.2 j.1)

theorem peel_left (v : List A) (E : Set (Path (A ⊕ B))) :
    w.slice ([],v) E =
      ∑' j : B × List A, p.draw j *
        (((w.L.map (outerStep List.reverse j)).prod w.R).map (atCut ([],v))) E := by
  have eq : w.exterior = mix p.draw (fun j => (w.L.map (outerStep List.reverse j)).prod w.R) :=
    (congrArg (fun ν => ν.prod w.R) w.back).trans (mix_left _ _ _)
  rw [slice,eq,mix_map _ _ (atCut_measurable _),mix_apply]

theorem cross (E : Set (Path (A ⊕ B))) :
    (∑' u, p.part u * ((w.slice (u,[])).map (shift 1)) E) =
      ∑' v, p.part v * w.slice ([],v) E := by
  simp_rw [w.peel_right,w.peel_left]
  exact exchange p (fun u v b =>
    (((w.L.map (outerStep List.reverse (b,u))).prod w.R).map (atCut ([],v))) E)
end Wall
end CutOverlaps.Renewal
end

/-! In a fixed gap every interior term telescopes. The boundary terms balance by exchanging complete blocks. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]
namespace Wall
variable {p : Model A B} (w : Wall p)

omit [Countable A] [Countable B] in
theorem interior_terms (t : List A) (E : Set (Path (A ⊕ B))) :
    (∑ i ∈ Finset.range t.length, p.part t *
      ((w.slice (t.take i,t.drop i)).map (shift 1)) E) =
    ∑ i ∈ Finset.range t.length, p.part t * w.slice (t.take (i+1),t.drop (i+1)) E := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [List.drop_eq_getElem_cons h,List.take_succ_eq_append_getElem h,w.advance]

theorem one_step : w.law.map (shift 1) = w.law := by
  ext E hE
  rw [law,mix_map _ _ (measurable_shift _),mix_apply,mix_apply,sum_splits,sum_splits]
  simp only [Model.split,List.take_append_drop]
  have to_range (t : List A) (f : ℕ → ℝ≥0∞) :=
    Fin.sum_univ_eq_sum_range f (t.length+1)
  conv_lhs =>
    arg 1
    ext t
    rw [to_range t (fun i => p.part t * ((w.slice (t.take i,t.drop i)).map (shift 1)) E),
      Finset.sum_range_succ,w.interior_terms,List.take_length,List.drop_length]
  conv_rhs =>
    arg 1
    ext t
    rw [to_range t (fun i => p.part t * w.slice (t.take i,t.drop i) E),
      Finset.sum_range_succ',List.take_zero,List.drop_zero]
  rw [ENNReal.tsum_add,ENNReal.tsum_add,w.cross]

theorem stationary (j : ℤ) : w.law.map (shift j) = w.law := by
  have pair (a b : ℤ) :
      w.law.map (shift (b+a)) = (w.law.map (shift a)).map (shift b) := by
    rw [Measure.map_map (measurable_shift _) (measurable_shift _)]
    congr 1
    ext z i
    exact congrArg z (add_assoc i b a).symm
  have zero : w.law.map (shift 0) = w.law := by
    rw [show shift (A := A ⊕ B) 0 = id by ext x i; simp [shift],Measure.map_id]
  have backwards : w.law.map (shift (-1)) = w.law := by
    have eq := pair 1 (-1)
    rwa [neg_add_cancel,zero,w.one_step,eq_comm] at eq
  induction j using Int.induction_on with
  | zero => exact zero
  | succ i ih => rw [pair,w.one_step,ih]
  | pred i ih => rw [sub_eq_add_neg,pair,backwards,ih]
end Wall
end CutOverlaps.Renewal
end

/-! A fresh past and a fresh future change only the weights of the two finite strings. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [MeasurableSpace A] [MeasurableSpace B]
namespace Wall
variable {p : Model A B} (w : Wall p)

theorem splice_slice (i j : List A × List A) :
    ((w.slice i).prod (w.slice j)).map (splice 0) = w.slice (i.1,j.2) := by
  have equ : (w.exterior.prod w.exterior).map (Prod.map Prod.fst Prod.snd) = w.exterior := by
    rw [←Measure.map_prod_map _ _ measurable_fst measurable_snd]
    simp only [exterior,Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul]
  have same : splice (A := A ⊕ B) 0 ∘ Prod.map (atCut i) (atCut j) =
      atCut (i.1,j.2) ∘ Prod.map Prod.fst Prod.snd := by
    ext z k
    by_cases h : k < 0 <;> simp [atCut,splice,h]
  rw [slice,slice,slice, Measure.map_prod_map _ _ (atCut_measurable _) (atCut_measurable _),
    Measure.map_map (measurable_splice _) ((atCut_measurable _).prodMap (atCut_measurable _)),same,
    ← Measure.map_map (atCut_measurable _) (measurable_fst.prodMap measurable_snd),equ]

variable [Countable A]

theorem split_law :
    joint w.law 0 = mix (fun z : (List A × List A) × (List A × List A) =>
      p.split z.1 * p.split z.2) (fun z => w.slice (z.1.1,z.2.2)) := by
  rw [joint,law,mix_prod,mix_map _ _ (measurable_splice _)]
  simp only [w.splice_slice]

theorem same_null (E : Set (Path (A ⊕ B))) :
    joint w.law 0 E = 0 ↔ w.law E = 0 := by
  rw [w.split_law,mix_zero _ (fun z : (List A × List A) × (List A × List A) => mul_ne_zero (p.split_ne z.1) (p.split_ne z.2)),
    law,mix_zero _ p.split_ne]
  exact ⟨fun h i => h (i,i),fun h z => h (z.1.1,z.2.2)⟩

def process [Countable B] : Process (A ⊕ B) where
  law := w.law
  prob := inferInstance
  stationary := w.stationary
  cut := fun {_} h => (w.same_null _).mpr h

theorem reverse_cut : w.law ≪ joint w.law 0 :=
  fun {_} h => (w.same_null _).mp h
end Wall
end CutOverlaps.Renewal
end

/-! The two exposed rays start at their bounding markers almost surely. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass (A ⊕ B)]

def starts (z : Ray A B) := ∃ b, z 0 = Sum.inr b

omit [Countable A] in
theorem starts_measurable : MeasurableSet {z : Ray A B | starts z} := by
  change MeasurableSet {z : Ray A B | ∃ b, z 0 = Sum.inr b}
  rw [setOf_exists]
  exact .iUnion fun b => (show Measurable (fun z : Ray A B => z 0) from measurable_pi_apply _) (measurableSet_singleton (Sum.inr b))

theorem starts_ae {p : Model A B} {μ : Measure (Ray A B)} {g : List A → List A}
    (h : Repeats p g μ) : ∀ᵐ z ∂μ, starts z := by
  rw [show μ = _ from h,ae_iff,mix_apply]
  refine ENNReal.tsum_eq_zero.mpr fun i => ?_
  rw [Measure.map_apply (outerStep_measurable _ _) (show MeasurableSet {z : Ray A B | ¬ starts z} from starts_measurable.compl)]
  have emp : outerStep g i ⁻¹' {z : Ray A B | ¬ starts z} = ∅ := by
    ext z
    exact iff_of_false (fun h => h ⟨i.1,rfl⟩) id
  rw [emp,measure_empty,mul_zero]

namespace Wall
variable {p : Model A B} (w : Wall p)

theorem outside : ∀ᵐ z ∂w.exterior, starts z.1 ∧ starts z.2 := by
  have l : ∀ᵐ a ∂w.exterior.map Prod.fst, starts a := by
    simp only [exterior,Measure.map_fst_prod,measure_univ,one_smul]
    exact starts_ae w.back
  have r : ∀ᵐ a ∂w.exterior.map Prod.snd, starts a := by
    simp only [exterior,Measure.map_snd_prod,measure_univ,one_smul]
    exact starts_ae w.front
  exact (ae_of_ae_map measurable_fst.aemeasurable l).and
    (ae_of_ae_map measurable_snd.aemeasurable r)

theorem event (i : List A × List A) {E : Set (Path (A ⊕ B))} (m : MeasurableSet E)
    (P : Prop) [Decidable P]
    (h : ∀ z : Pair A B, starts z.1 → starts z.2 → (atCut i z ∈ E ↔ P)) :
    w.slice i E = if P then 1 else 0 := by
  rw [slice,Measure.map_apply (atCut_measurable _) m]
  have eq : atCut i ⁻¹' E =ᵐ[w.exterior] {z | P} := by
    filter_upwards [w.outside] with z hz
    exact propext (h z hz.1 hz.2)
  rw [measure_congr eq]
  by_cases e : P <;> simp [e]

end Wall
end CutOverlaps.Renewal
end

/-! The law of the observed finite strings, jointly and after independently resampling the two sides. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass (A ⊕ B)]
namespace Wall
variable {p : Model A B} (w : Wall p)

theorem inspect {E : Set (Path (A ⊕ B))} (hE : MeasurableSet E) (u v : List A)
    (h : ∀ i (z : Pair A B), starts z.1 → starts z.2 → (atCut i z ∈ E ↔ i = (u,v))) :
    w.law E = p.part (u ++ v) := by
  have part (i : List A × List A) : w.slice i E = if i = (u,v) then 1 else 0 :=
    w.event i hE _ (h i)
  rw [law,mix_apply]
  simp [part,Model.split]

theorem separate {E : Set (Path (A ⊕ B))} (hE : MeasurableSet E) (u v : List A)
    (h : ∀ i (z : Pair A B), starts z.1 → starts z.2 → (atCut i z ∈ E ↔ i = (u,v))) :
    joint w.law 0 E = (∑' a, p.part (u ++ a)) * ∑' b, p.part (b ++ v) := by
  have part (i : List A × List A) : w.slice i E = if i = (u,v) then 1 else 0 :=
    w.event i hE _ (h i)
  rw [split_law,mix_apply,ENNReal.tsum_prod',←ENNReal.tsum_mul_right]
  have r (i : List A × List A) :
      (∑' j : List A × List A, p.split i * p.split j * w.slice (i.1,j.2) E) =
      if i.1 = u then p.split i * ∑' b, p.part (b ++ v) else 0 := by
    rw [ENNReal.tsum_prod']
    by_cases eq : i.1 = u
    · simp [part,eq, Model.split, ← ENNReal.tsum_mul_left]
    simp [part,eq]
  simp_rw [r]
  rw [ENNReal.tsum_prod']
  rw [tsum_eq_single u]
  · simp [Model.split]
  intro b hb
  simp [hb]
end Wall
end CutOverlaps.Renewal
end

/-! The two marker distances are genuine finite observations of the path. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}

def older (x : Path (A ⊕ B)) : Ray A B := fun i => x (- (i:ℤ) - 1)
def later (x : Path (A ⊕ B)) : Ray A B := fun i => x i

theorem older_cut (i : List A × List A) (z : Pair A B) :
    older (atCut i z) = push i.1.reverse z.1 := by
  funext n
  simp [older,atCut,show - (n:ℤ) - 1 < 0 by omega]

theorem later_cut (i : List A × List A) (z : Pair A B) :
    later (atCut i z) = push i.2 z.2 := by
  funext n
  simp [later,atCut]

theorem push_bit {v : List A} (z : Ray A B) {j : ℕ} (h : j < v.length) :
    push v z j = Sum.inl v[j] := by
  induction v generalizing j with
  | nil => simp at h
  | cons a v ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

theorem push_end (v : List A) (z : Ray A B) : push v z v.length = z 0 := by
  induction v with
  | nil => rfl
  | cons a v ih => exact ih

def waiting (z : Ray A B) (n : ℕ) :=
  (∀ i, i < n → ∃ a, z i = Sum.inl a) ∧ ∃ b, z n = Sum.inr b

theorem wait_push (v : List A) {z : Ray A B} (h : starts z) :
    waiting (push v z) v.length := by
  refine ⟨fun i hi => ⟨_,push_bit z hi⟩,?_⟩
  rwa [push_end]

theorem wait_unique {z : Ray A B} {n m : ℕ} (a : waiting z n) (b : waiting z m) :
    n = m := by
  rcases lt_trichotomy n m with l|e|r
  · obtain ⟨_,p⟩ := a.2
    obtain ⟨_,q⟩ := b.1 n l
    rw [p] at q
    contradiction
  · exact e
  obtain ⟨_,p⟩ := b.2
  obtain ⟨_,q⟩ := a.1 m r
  rw [p] at q
  contradiction

def gap (u v : ℕ) : Set (Path (A ⊕ B)) := {x | waiting (older x) u ∧ waiting (later x) v}

theorem gap_cut (i : List A × List A) (z : Pair A B) (a : starts z.1) (b : starts z.2) (u v : ℕ) :
    atCut i z ∈ gap u v ↔ i.1.length = u ∧ i.2.length = v := by
  have l := wait_push i.1.reverse a
  rw [List.length_reverse] at l
  have r := wait_push i.2 b
  simp only [gap,mem_setOf_eq,older_cut,later_cut]
  exact ⟨fun h => ⟨wait_unique l h.1,wait_unique r h.2⟩,
    fun h => ⟨h.1 ▸ l,h.2 ▸ r⟩⟩

variable [MeasurableSpace A] [MeasurableSpace B]

theorem older_measurable : Measurable (older (A:=A) (B:=B)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem later_measurable : Measurable (later (A:=A) (B:=B)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable [Countable A] [Countable B] [MeasurableSingletonClass (A ⊕ B)]

theorem waiting_measurable (n : ℕ) : MeasurableSet {z : Ray A B | waiting z n} := by
  have h (i : ℕ) : Measurable (fun z : Ray A B => z i) := measurable_pi_apply i
  unfold waiting
  rw [setOf_and]
  apply MeasurableSet.inter
  · simp only [setOf_forall,setOf_exists]
    exact .iInter fun i => .iInter fun _ => .iUnion fun a =>
      h i (measurableSet_singleton (Sum.inl a))
  rw [setOf_exists]
  exact .iUnion fun b => h n (measurableSet_singleton (Sum.inr b))

theorem gap_measurable (u v : ℕ) : MeasurableSet (gap (A:=A) (B:=B) u v) :=
  ((waiting_measurable u).preimage older_measurable).inter
    ((waiting_measurable v).preimage later_measurable)
end CutOverlaps.Renewal
end

/-! Positive probabilities of each symbol, hence of every finite spelling. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass (A ⊕ B)]
namespace Wall
variable {p : Model A B} (w : Wall p)

theorem first_marker {s : B} : w.R {z | z 0 = Sum.inr s} ≠ 0 := by
  have h : MeasurableSet {z : Ray A B | z 0 = Sum.inr s} :=
    (show Measurable (fun z : Ray A B => z 0) from measurable_pi_apply _)
      (measurableSet_singleton _)
  have nz (i : B × List A) : p.draw i ≠ 0 :=
    mul_ne_zero (p.full _) (ENNReal.ofReal_pos.mpr (p.weight _)).ne'
  rw [show w.R = _ from w.front,ne_eq,mix_zero _ nz]
  intro bad
  have imp := bad (s,[])
  rw [Measure.map_apply (outerStep_measurable _ _) h] at imp
  have all : outerStep id (s,[]) ⁻¹' {z : Ray A B | z 0 = Sum.inr s} = univ :=
    eq_univ_of_forall fun _ => rfl
  rw [all,measure_univ] at imp
  exact one_ne_zero imp

theorem positive : w.process.Positive := by
  intro a
  have h : MeasurableSet {x : Path (A ⊕ B) | x 0 = a} :=
    (show Measurable (fun x : Path (A ⊕ B) => x 0) from measurable_pi_apply _)
      (measurableSet_singleton _)
  change 0 < (w.law _).toReal
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [law,ne_eq,mix_zero _ p.split_ne]
  intro bad
  cases a with
  | inl b =>
    have e := bad ([],[b])
    rw [slice,Measure.map_apply (atCut_measurable _) h] at e
    have all : atCut ([],[b]) ⁻¹' {x : Path (A ⊕ B) | x 0 = Sum.inl b} = univ :=
      eq_univ_of_forall fun _ => rfl
    rw [all,measure_univ] at e
    exact one_ne_zero e
  | inr b =>
    have e := bad ([],[])
    change (w.exterior.map (atCut ([],[]))) _ = 0 at e
    rw [Measure.map_apply (atCut_measurable _) h] at e
    have right : w.exterior.map Prod.snd = w.R := by simp [exterior]
    apply w.first_marker (s:=b)
    rw [←right,Measure.map_apply measurable_snd]
    · exact e
    exact (show Measurable (fun z : Ray A B => z 0) from measurable_pi_apply _)
      (measurableSet_singleton _)

theorem full_support [Finite (A ⊕ B)] {n : ℕ} (v : Word (A ⊕ B) n) :
    0 < w.process.law.real (cylinder 0 v) :=
  w.process.cylinder_pos w.positive v
end Wall
end CutOverlaps.Renewal
end
