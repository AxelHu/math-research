import CutOverlaps.RotationCompactGroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Positive words are dense in the compact rotation hull and, when
restricted to its identity component, dense in that component. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Shuffle
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}
variable {I : Type*} {a b : List A}

def rotation (s : A → RatioMark K) (w : List A) :=
  (w.map fun i => (s i).unitaryPart).prod

theorem append (s : A → RatioMark K) (a b : List A) :
    rotation s (a++b) = rotation s a * rotation s b := by
  simp only [rotation,List.map_append,List.prod_append]

theorem rotation_mem (s : A → RatioMark K) (a : List A) : rotation s a ∈ hull s := by
  induction a with
  | nil => exact (hull s).one_mem
  | cons i a ih =>
    exact (hull s).mul_mem ((Nearby.generated s).le_topologicalClosure (Nearby.letters s i)) ih

theorem dense (s : A → RatioMark K) :
    (hull s : Set (Turn K)) ⊆ closure (Set.range (rotation s)) := by
  let S : Set (Turn K) := Set.range fun i => (s i).unitaryPart
  change closure (Subgroup.closure S : Set (Turn K)) ⊆ _
  rw [←closure_submonoidClosure_eq_closure_subgroupClosure]
  apply closure_mono
  intro g hg
  induction hg using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨[i],by simp [rotation]⟩
  | one => exact ⟨[],rfl⟩
  | mul _ _ _ _ hy hz =>
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := hz
    exact ⟨a++b,append s a b⟩

theorem approximate [Nonempty A] (h : U ∈ hull s) (pos : 0 < ε) :
    ∃ w : List A, w ≠ [] ∧ dist U (rotation s w) < ε := by
  let i := Classical.arbitrary A
  let g := (s i).unitaryPart
  have mem : g ∈ hull s := (Nearby.generated s).le_topologicalClosure (Nearby.letters s i)
  obtain ⟨_,⟨w,rfl⟩,le⟩ := Metric.mem_closure_iff.mp (dense s
    ((hull s).mul_mem ((hull s).inv_mem mem) h)) ε pos
  refine ⟨i::w,List.cons_ne_nil _ _,?_⟩
  have near := (Rotor.left g (g⁻¹*U) (rotation s w)).trans_lt le
  rw [mul_inv_cancel_left] at near
  exact near

def inside (s : A → RatioMark K) := component (hull s)

def positive (s : A → RatioMark K) := {U ∈ inside s | ∃ w : List A, w ≠ [] ∧ rotation s w = U}

theorem dense_inside [Nonempty A] (s : A → RatioMark K) :
    (inside s : Set (Turn K)) ⊆ closure (positive s) := by
  letI : CompactSpace (hull s) :=
    isCompact_iff_compactSpace.mp (Nearby.generated s).isClosed_topologicalClosure.isCompact
  obtain ⟨r,pr,small⟩ := CompactTurn.radius (hull s)
  intro U hu
  have h := CompactTurn.within (hull s) hu
  refine Metric.mem_closure_iff.mpr fun ε pe => ?_
  obtain ⟨w,live,le⟩ := approximate h (lt_min pe pr)
  have tiny : Rotor.step (rotation s w*U⁻¹) < r :=
    (step_quotient _ _).trans_lt ((gap_symm _ _).trans_lt (lt_min_iff.mp le).2)
  have ok := small _ ((hull s).mul_mem (rotation_mem _ _) ((hull s).inv_mem h)) tiny
  have here := (inside s).mul_mem ok hu
  rw [inv_mul_cancel_right] at here
  exact ⟨_,⟨here,w,live,rfl⟩,(lt_min_iff.mp le).1⟩

end Shuffle
end CutOverlaps.Dictionary.MetricCode
end

/-! Simultaneous choices of spellings with identical counts and one coset
are closed under concatenation. Their compact closure is a subgroup. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Shuffle
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}
variable {I : Type*} {a b : List A}

theorem conjugate (hu : U ∈ hull s) (hw : W ∈ CompactTurn.kernel s) :
    U*W*U⁻¹ ∈ CompactTurn.kernel s := by
  let f : Turn K →* Turn K := (MulAut.conj U).toMonoidHom
  have cont : Continuous f :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact CompactTurn.normal (hull s) f cont (fun _ h =>
    (hull s).mul_mem ((hull s).mul_mem hu h) ((hull s).inv_mem hu)) W hw

def equalCoset (s : A → RatioMark K) (Y : I → Turn K) :=
  (∀ i, Y i ∈ inside s) ∧ ∀ i j, Y i * (Y j)⁻¹ ∈ CompactTurn.kernel s

theorem equalCoset.mul {Y Z : I → Turn K} (h : equalCoset s Y) (g : equalCoset s Z) :
    equalCoset s (Y*Z) := by
  refine ⟨fun i => (inside s).mul_mem (h.1 i) (g.1 i),fun i j => ?_⟩
  have a := conjugate (CompactTurn.within (hull s) (h.1 i)) (g.2 i j)
  have b := (CompactTurn.kernel s).mul_mem a (h.2 i j)
  simp only [Pi.mul_apply,mul_inv_rev]
  convert b using 1
  group

def spellings (s : A → RatioMark K) (I : Type*) : Submonoid (I → Turn K) where
  carrier := {Y | equalCoset s Y ∧ ∃ w : I → List A,
    (∀ i j, (w i).Perm (w j)) ∧ ∀ i, rotation s (w i) = Y i}
  one_mem' := by
    refine ⟨⟨fun _ => (inside s).one_mem,fun _ _ => ?_⟩,fun _ => [],fun _ _ => .refl _,fun _ => rfl⟩
    simp
  mul_mem' := by
    rintro Y Z ⟨h,w,same,eq⟩ ⟨g,v,match',link⟩
    refine ⟨h.mul g,fun i => w i ++ v i,fun i j => (same i j).append (match' i j),fun i => ?_⟩
    rw [append,eq,link,Pi.mul_apply]

def family (s : A → RatioMark K) (I : Type*) :=
  (Subgroup.closure (spellings s I : Set (I → Turn K))).topologicalClosure

theorem family_eq (s : A → RatioMark K) (I : Type*) :
    (family s I : Set (I → Turn K)) = closure (spellings s I : Set (I → Turn K)) := by
  unfold family
  rw [Subgroup.topologicalClosure_coe,←closure_submonoidClosure_eq_closure_subgroupClosure,
    Submonoid.closure_eq]

theorem exact_mem {Y : I → Turn K} (hy : Y ∈ spellings s I) : Y ∈ family s I :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hy)

end Shuffle
end CutOverlaps.Dictionary.MetricCode
end

/-! Swapping two whole positive words in a selected coordinate preserves
the label exactly, while inserting their commutator in that coordinate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Shuffle
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}
variable {I : Type*} {a b : List A}

def swap (i : I) (U W : Turn K) : I → Turn K :=
  fun j => if j = i then U*W else W*U

theorem swappable (i : I) (hu : U ∈ inside s) (hw : W ∈ inside s) :
    equalCoset s (swap i U W) := by
  constructor
  · intro j
    by_cases eq : j = i
    · rw [swap,if_pos eq]
      exact (inside s).mul_mem hu hw
    rw [swap,if_neg eq]
    exact (inside s).mul_mem hw hu
  intro j k
  by_cases e : j = i <;> by_cases f : k = i
  · simp [swap,e,f]
  · simpa only [swap,if_pos e,if_neg f,mul_inv_rev,mul_assoc,commutatorElement_def]
      using bracket (G := hull s) hu hw
  · simpa only [swap,if_neg e,if_pos f,mul_inv_rev,mul_assoc,commutatorElement_def]
      using bracket (G := hull s) hw hu
  simp [swap,e,f]

theorem swapped (i : I) (hu : U ∈ positive s) (hw : W ∈ positive s) :
    swap i U W ∈ family s I := by
  obtain ⟨u,a,_,rfl⟩ := hu
  obtain ⟨w,b,_,rfl⟩ := hw
  let v := fun j : I => if j = i then a++b else b++a
  have perm (j) : (v j).Perm (a++b) := by
    unfold v
    split
    · exact List.Perm.refl _
    exact List.perm_append_comm
  refine exact_mem ⟨swappable i u w,v,fun j k => (perm j).trans (perm k).symm,fun j => ?_⟩
  by_cases e : j = i <;> simp only [v,swap,e,↓reduceIte,append]

theorem lift [Nonempty A] {f : Turn K → I → Turn K} (co : Continuous f)
    (base : ∀ V ∈ positive s, f V ∈ family s I) (ok : U ∈ inside s) :
    f U ∈ family s I := by
  have closed : IsClosed (f ⁻¹' (family s I : Set (I → Turn K))) :=
    (Subgroup.isClosed_topologicalClosure _).preimage co
  exact closure_minimal (fun V hv => base V hv) closed (dense_inside s ok)

theorem diagonal [Nonempty A] (I : Type*) (hu : U ∈ inside s) :
    (fun _ : I => U) ∈ family s I := by
  refine lift (f := fun V _ => V) (continuous_pi fun _ => continuous_id) ?_ hu
  rintro V ⟨hv,a,_,rfl⟩
  exact exact_mem ⟨⟨fun _ => hv,fun _ _ => by simp⟩,fun _ => a,fun _ _ => .refl _,fun _ => rfl⟩

theorem swapped_limit [Nonempty A] (i : I) (hu : U ∈ inside s) (hw : W ∈ inside s) :
    swap i U W ∈ family s I := by
  refine lift (f := fun V => swap i V W) ?_ (fun V hv => ?_) hu
  · refine continuous_pi fun j => ?_
    by_cases e : j = i <;> simp only [swap,e,↓reduceIte] <;> fun_prop
  refine lift (f := swap i V) ?_ (fun _ hw => swapped i hv hw) hw
  refine continuous_pi fun j => ?_
  by_cases e : j = i <;> simp only [swap,e,↓reduceIte] <;> fun_prop

end Shuffle
end CutOverlaps.Dictionary.MetricCode
end

/-! Every tuple from the closed derived group can be approximated at
once by a family of rearrangements with exactly the same label. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Shuffle
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}
variable {I : Type*} {a b : List A}

def spike (i : I) : Turn K →* (I → Turn K) where
  toFun U j := if j = i then U else 1
  map_one' := funext fun _ => by simp
  map_mul' U W := by
    funext j
    rw [Pi.mul_apply]
    split <;> simp

theorem spike_continuous (i : I) : Continuous (spike i : Turn K → I → Turn K) := by
  refine continuous_pi fun j => ?_
  change Continuous (fun U : Turn K => if j = i then U else 1)
  split <;> fun_prop

variable [Nonempty A]

theorem isolated (i : I) (hu : U ∈ inside s) (hw : W ∈ inside s) :
    spike i ⁅U,W⁆ ∈ family s I := by
  have a := swapped_limit i hu hw
  have b := diagonal I ((inside s).mul_mem hw hu)
  have c := (family s I).mul_mem a ((family s I).inv_mem b)
  rw [show spike i ⁅U,W⁆ = swap i U W * (fun _ : I => W*U)⁻¹ from ?_]
  · exact c
  funext j
  change (if j = i then ⁅U,W⁆ else 1) = (if j = i then U*W else W*U)*(W*U)⁻¹
  split
  · simp only [commutatorElement_def,mul_inv_rev,mul_assoc]
  exact (mul_inv_cancel _).symm

theorem spike_mem (i : I) (hu : U ∈ CompactTurn.kernel s) :
    spike i U ∈ family s I := by
  have sub : ⁅inside s,inside s⁆ ≤ (family s I).comap (spike i) :=
    Subgroup.commutator_le.mpr fun _ ha _ hb => isolated i ha hb
  have closed : IsClosed ((family s I).comap (spike i) : Set (Turn K)) :=
    (Subgroup.isClosed_topologicalClosure _).preimage (spike_continuous i)
  exact Subgroup.topologicalClosure_minimal _ sub closed hu

theorem assembled [Fintype I] {Y : I → Turn K} (ok : ∀ i, Y i ∈ CompactTurn.kernel s) :
    Y ∈ family s I := by
  let mask (T : Finset I) (j : I) := if j ∈ T then Y j else 1
  have make (T : Finset I) : mask T ∈ family s I := by
    induction T using Finset.induction_on with
    | empty =>
      rw [show mask ∅ = 1 by funext j; simp [mask]]
      exact (family s I).one_mem
    | @insert i T hi ih =>
      have eq : mask (insert i T) = spike i (Y i) * mask T := by
        funext j
        change mask (insert i T) j = (if j = i then Y i else 1)*mask T j
        by_cases e : j = i
        · subst j
          simp [mask,hi]
        simp [mask,e]
      rw [eq]
      exact (family s I).mul_mem (spike_mem i (ok i)) ih
  exact (show mask Finset.univ = Y by funext i; simp [mask]) ▸ make Finset.univ

end Shuffle
end CutOverlaps.Dictionary.MetricCode
end

/-! The simultaneous approximation uses a common nonempty length,
allowing repetitions among the target rotations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Shuffle
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}
variable {I : Type*} {a b : List A}
variable [Nonempty A] [Fintype I]

theorem nonempty_word (s : A → RatioMark K) :
    ∃ a : List A, a ≠ [] ∧ rotation s a ∈ inside s := by
  obtain ⟨_,⟨h,a,live,rfl⟩,_⟩ :=
    Metric.mem_closure_iff.mp (dense_inside s (inside s).one_mem) 1 zero_lt_one
  exact ⟨a,live,h⟩

theorem targets {Y : I → Turn K} (ok : ∀ i, Y i ∈ CompactTurn.kernel s)
    (pos : 0 < ε) :
    ∃ w : I → List A, (∀ i, w i ≠ []) ∧ (∀ i j, (w i).Perm (w j)) ∧
      equalCoset s (fun i => rotation s (w i)) ∧ ∀ i, dist (Y i) (rotation s (w i)) < ε := by
  obtain ⟨a,live,insideA⟩ := nonempty_word s
  let Z := fun _ : I => rotation s a
  have zo : equalCoset s Z := ⟨fun _ => insideA,fun _ _ => by simp [Z]⟩
  have mem := (family s I).mul_mem (assembled ok) ((family s I).inv_mem (diagonal I insideA))
  change Y * Z⁻¹ ∈ (family s I : Set (I → Turn K)) at mem
  rw [family_eq] at mem
  obtain ⟨U,⟨hu,w,perm,eq⟩,le⟩ := Metric.mem_closure_iff.mp mem ε pos
  have same : (fun i => rotation s (w i ++ a)) = U * Z :=
    funext fun i => (append s _ _).trans (congrArg (· * rotation s a) (eq i))
  refine ⟨fun i => w i ++ a,fun i => ?_,fun i j => (perm i j).append_right a,?_,?_⟩
  · simp [live]
  · rw [same]
    exact hu.mul zo
  intro i
  rw [append,eq]
  have close := (dist_pi_lt_iff pos).mp le i
  have h := (Rotor.right (Z i) (Y i*(Z i)⁻¹) (U i)).trans_lt close
  rw [inv_mul_cancel_right] at h
  exact h

end Shuffle
end CutOverlaps.Dictionary.MetricCode
end

/-! Simultaneous positive finite-word approximation of prescribed rotations
in the compact kernel, with equal length, ratio, counts and rotation coset. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Shuffle
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}
variable {I : Type*} {a b : List A}

def mark (s : A → RatioMark K) (w : List A) := (w.map s).prod

theorem ratio (s : A → RatioMark K) (w : List A) :
    (mark s w).ratio = (w.map fun i => (s i).ratio).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    exact congrArg ((s i).ratio * ·) ih

theorem turn (s : A → RatioMark K) (w : List A) :
    (mark s w).unitaryPart = rotation s w := by
  induction w with
  | nil => exact DFunLike.ext _ _ (fun x => unitary_id x)
  | cons i w ih =>
    change (s i * mark s w).unitaryPart = (s i).unitaryPart * rotation s w
    rw [←ih]
    exact DFunLike.ext _ _ (fun x => compose_unitary _ _ x)

theorem product_path (s : A → RatioMark K) (n : ℕ) (x : Path A) :
    mark s (List.ofFn (block 0 n x)) = multiply s n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last : block 0 (n+1) x (Fin.last n) = x n := by simp [MobiusOverlaps.Cuts.block]
    rw [List.ofFn_succ',List.concat_eq_append,mark,List.map_append,List.prod_append,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,last,multiply,←ih]
    rfl

variable [Nonempty A] [Fintype I] [Nonempty I]

theorem simultaneous {Y : I → Turn K} (ok : ∀ i, Y i ∈ CompactTurn.kernel s)
    (pos : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : I → Word A n,
      (∀ i j, (List.ofFn (w i)).Perm (List.ofFn (w j))) ∧
      (∀ i j, (multiply s n (extend (w i))).ratio = (multiply s n (extend (w j))).ratio) ∧
      equalCoset s (fun i => (multiply s n (extend (w i))).unitaryPart) ∧
      ∀ i, dist (Y i) (multiply s n (extend (w i))).unitaryPart < ε := by
  obtain ⟨v,live,perm,same,near⟩ := targets ok pos
  let j := Classical.arbitrary I
  let n := (v j).length
  have word (i) : ∃ u : Word A n, List.ofFn u = v i := by
    have eq : n = (v i).length := (perm j i).length_eq
    rw [eq]
    exact ⟨(v i).get,List.ofFn_get _⟩
  choose w eq using word
  have prod (i) : multiply s n (extend (w i)) = mark s (v i) := by
    rw [←product_path,read_extend,eq]
  refine ⟨n,List.length_pos_iff.mpr (live _),w,?_,?_,?_,?_⟩
  · simpa only [eq] using (show ∀ i k, (v i).Perm (v k) from perm)
  · intro i k
    rw [prod,prod,ratio,ratio]
    exact ((perm i k).map _).prod_eq
  · simpa only [prod,turn] using same
  simpa only [prod,turn] using near

end Shuffle
end CutOverlaps.Dictionary.MetricCode
end
