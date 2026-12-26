import CutOverlaps.JunctionBumps
import CutOverlaps.RotationTransportLaws

/-! Common initial and terminal lists determine the two boundary words. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

theorem front {l b : List A} {w : Word A n} (h : r ≤ n) (hl : r ≤ l.length)
    (e : List.ofFn w = l ++ b) (i : Fin r) :
    (Layer.edge h w).1 i = l.get ⟨i.val,i.isLt.trans_le hl⟩ := by
  have a := congrArg (fun t => t[i.val]?) e
  simpa [List.getElem?_ofFn, List.getElem?_append_left (i.isLt.trans_le hl),
    i.isLt.trans_le hl,i.isLt.trans_le h,Layer.edge] using a

theorem rear {l b : List A} {w : Word A n} (h : r ≤ n) (hb : r ≤ b.length)
    (e : List.ofFn w = l ++ b) (i : Fin r) :
    (Layer.edge h w).2 i = b.get ⟨b.length-r+i.val,by omega⟩ := by
  have len : n = l.length + b.length := by simpa using congrArg List.length e
  have a := congrArg (fun t => t[n-r+i.val]?) e
  have l1 : l.length ≤ n-r+i.val := by omega
  have l2 : n-r+i.val < n := by omega
  have l3 : n-r+i.val-l.length = b.length-r+i.val := by omega
  have l4 : b.length-r+i.val < b.length := by omega
  simpa [List.getElem?_ofFn,List.getElem?_append_right l1,l2,l3,l4,Layer.edge] using a

theorem border {l b : List A} (h : r ≤ n) (hl : r ≤ l.length) (hb : r ≤ b.length) :
    ∃ e : Word A r × Word A r, ∀ (w : Word A n) (y : List A),
      List.ofFn w = l ++ y ++ b → Layer.edge h w = e := by
  refine ⟨(fun i => l.get ⟨i.val,i.isLt.trans_le hl⟩,
    fun i => b.get ⟨b.length-r+i.val,by omega⟩),fun w y e => ?_⟩
  exact Prod.ext (funext (front h hl (e.trans (List.append_assoc _ _ _))))
    (funext (rear h hb e))
end Bridge
end CutOverlaps.History.Junction
end

/-! The initial smoothing estimate can be met on actual words, with the given exterior blocks. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind
variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}

variable {I : Type*} [Fintype I] {k : ℕ}

theorem design (pu : 0 < u) (sz : δ + δ + δ ≤ u * weight μ u)
    (Y : I → CompactTurn.kernel s) (base : I) (one : Y base = 1)
    (net : ∀ y : CompactTurn.kernel s, ∃ i, dist y (Y i) < δ)
    (w : Fin k → List A) (σ : I → Equiv.Perm (Fin k))
    (close : ∀ i, dist (Y i).val (Shuffle.rotation s (pieces w (σ i))) < δ)
    (same : ∀ i j, Shuffle.rotation s (pieces w (σ i)) *
        (Shuffle.rotation s (pieces w (σ j)))⁻¹ ∈ CompactTurn.kernel s)
    (l b : List A) (v : I → Word A n) (e : ∀ i, List.ofFn (v i) = l ++ pieces w (σ i) ++ b) :
    ∃ q, WordTurn.label μ u q (readWord s ∘ v) := by
  obtain ⟨P,eq,cov⟩ := rebase (f := fun i => Shuffle.rotation s (pieces w (σ i)))
    same Y base one close net
  obtain ⟨q,spread⟩ := net_spread pu P (μ := μ)
    (fun y => let ⟨i,h⟩ := cov y; ⟨i,h.trans_le sz⟩)
  let D := fun i => Shuffle.mark s (pieces w (σ i))
  have core : WordTurn.label μ u q D := by
    refine ⟨(D base).ratio,_,P,Shuffle.rotation_mem s (pieces w (σ base)),
      fun i _ => ⟨same_ratio s w _ _,?_⟩,spread⟩
    rw [show (D i).unitaryPart = _ from Shuffle.turn _ _]
    exact eq i
  have go (a : List A) : (Shuffle.mark s a).unitaryPart ∈ hull s := by
    rw [Shuffle.turn]
    exact Shuffle.rotation_mem _ _
  have eq' : (readWord s ∘ v) = fun i => Shuffle.mark s l * D i * Shuffle.mark s b := by
    funext i
    simp only [Function.comp_apply,readWord,e,Shuffle.mark,D,List.map_append,List.prod_append]
  rw [eq']
  exact ⟨q,frame core (go _) (go _)⟩
end Bridge
end CutOverlaps.History.Junction
end

/-! A spread word measure comes with a finite carrier. The carrier may be enlarged freely. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind
variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

open scoped ENNReal

def spreadWords (μ : Measure (CompactTurn.kernel s)) (u : ℝ) : Layer.Property A :=
  fun n q => ∃ S : Finset (Word A n), q (↑S : Set _)ᶜ = 0 ∧
    WordTurn.label μ u (Layer.atoms S q) (readWord s ∘ Subtype.val)

variable {q : Measure (Word A n)} [IsProbabilityMeasure q] {S T : Finset (Word A n)}

omit [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure q] in
theorem larger (h : q (↑S : Set _)ᶜ = 0) (sub : S ⊆ T) : q (↑T : Set _)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (Finset.coe_subset.mpr sub)) h

omit [Countable A] in
theorem enlarge (h : q (↑S : Set _)ᶜ = 0) (sub : S ⊆ T)
    (l : WordTurn.label μ u (Layer.atoms S q) (readWord s ∘ Subtype.val)) :
    WordTurn.label μ u (Layer.atoms T q) (readWord s ∘ Subtype.val) := by
  let f : S → T := fun x => ⟨x.val,sub x.property⟩
  obtain ⟨d,U,P,mem,ok,spr⟩ := l
  refine relabel f mem ok (Layer.atoms_law (larger h sub)) (C := 1) ?_
    (fun x => by rw [one_mul];exact spr.high x)
  intro y
  rw [one_mul]
  by_cases hy : y.val ∈ S
  · let x : S := ⟨y.val,hy⟩
    have e : f x = y := rfl
    unfold Offer.image
    apply le_trans _ (Finset.single_le_sum _ (Finset.mem_univ x))
    · simp [e,Layer.atoms,x]
    intro z _
    split
    · exact measureReal_nonneg
    · exact le_rfl
  have a : q {y.val} = 0 := measure_mono_null (singleton_subset_iff.mpr hy) h
  have z : Layer.atoms T q y = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr a
  rw [z]
  exact Offer.image_nn f spr.prob y
end Bridge
end CutOverlaps.History.Junction
end

/-! An indexed design gives a measure on words. Repeated words are combined before measuring the density. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind
variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

open scoped ENNReal

theorem push_design {I : Type*} [Fintype I] (v : I → Word A n)
    {a : I → ℝ} (l : WordTurn.label μ u a (readWord s ∘ v)) :
    ∃ q, Layer.FiniteLaw q ∧ spreadWords μ u n q ∧ ∀ x, q {x} ≠ 0 → ∃ i, v i = x := by
  let S := Finset.univ.image v
  let f (i : I) : S := ⟨v i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨d,U,P,mem,ok,sp⟩ := l
  let b := Offer.image f a
  have hb : Offer.law b := image_law f sp.prob
  have lb : WordTurn.label μ u b (readWord s ∘ Subtype.val) :=
    relabel f mem ok hb (C := 1) (fun _ => (one_mul _).symm.le)
      (fun x => by rw [one_mul]; exact sp.high x)
  let q := (Offer.measure b).map (Subtype.val : S → Word A n)
  have fin : Layer.FiniteLaw (Offer.measure b) := ⟨hb.prob,Set.toFinite _⟩
  have live (x) (hx : q {x} ≠ 0) : x ∈ S := by
    obtain ⟨y,_,rfl⟩ := Layer.map_live (μ := Offer.measure b) (B := Subtype.val) hx
    exact y.property
  have eq : Layer.atoms S q = b := by
    funext x
    unfold Layer.atoms q
    rw [map_measureReal_apply (measurable_of_finite _)
      (measurableSet_singleton _)]
    have e : (Subtype.val : S → Word A n) ⁻¹' {x.val} = {x} := by
      ext y
      exact Subtype.val_injective.eq_iff
    rw [e,hb.real]
  refine ⟨q,fin.map _,⟨S,Layer.null_of_out (fun x hx h => h (live x hx)),by rwa [eq]⟩,?_⟩
  intro x hx
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (live x hx)
  exact ⟨i,e⟩
end Bridge
end CutOverlaps.History.Junction
end

/-! The seed law can avoid any one event of sufficiently small source probability, for every requested boundary width. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind
variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

open scoped ENNReal

theorem seed [Nonempty A] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (pu : 0 < u) :
    Layer.Seed p (spreadWords μ u) := by
  let δ := u * weight μ u / 3
  have pd : 0 < δ := div_pos (mul_pos pu (weight_pos μ u)) (by norm_num)
  have size : δ + δ + δ ≤ u * weight μ u := by unfold δ; linarith
  obtain ⟨F,_,fin,cov⟩ :=
    (isCompact_univ (X := CompactTurn.kernel s)).finite_cover_balls pd
  let I := insert 1 F
  let z : I := ⟨1,mem_insert _ _⟩
  letI : Nonempty I := ⟨z⟩
  have fi : I.Finite := fin.insert _
  letI := fi.fintype
  have net (y : CompactTurn.kernel s) : ∃ i : I, dist y i.val < δ := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cov (mem_univ y))
    exact ⟨⟨i,mem_insert_of_mem _ hi⟩,Metric.mem_ball.mp h⟩
  obtain ⟨k,P,σ,⟨t,pt,all⟩,ok⟩ := menu tr pos (fun i : I => i.val) pd
  refine ⟨t,pt,fun r => ?_⟩
  obtain ⟨n,h,pn,find⟩ := all r
  refine ⟨n,h,pn,fun T cheap => ?_⟩
  obtain ⟨l,b,w,hl,hb,hw,run⟩ := find T cheap
  choose v nv eq using fun i => run (σ i)
  obtain ⟨near,same⟩ := ok w hw
  obtain ⟨q,lq⟩ := design pu size (fun i : I => i.val) z rfl net w σ near same l b v eq
  obtain ⟨ν,hν,prop,live⟩ := push_design v lq
  have le : r ≤ n := by omega
  obtain ⟨e,he⟩ := border le hl hb
  refine ⟨ν,hν,⟨le,e,?_⟩,prop,Layer.null_of_out ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := live x hx
    exact he _ _ (eq i)
  intro x hx
  obtain ⟨i,rfl⟩ := live x hx
  exact nv i
end Bridge
end CutOverlaps.History.Junction
end

/-! The rotation and ratio read along a joined word are the product in block order. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

open WordTurn Offer
variable {k : ℕ}

theorem list_join (w : Fin k → Word A n) :
    List.ofFn (Layer.join w) = (List.ofFn w).flatMap List.ofFn := by
  rw [List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  congr 1
  apply congrArg
  funext i
  change List.ofFn _ = List.ofFn (w i)
  congr 1
  funext j
  apply Eq.trans _ (Layer.join_at w i j)
  apply congrArg
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  ring

theorem read_join (s : A → RatioMark K) (w : Fin k → Word A n) :
    readWord s (Layer.join w) = WordTurn.compose (fun _ => readWord s) w := by
  rw [readWord,list_join,List.flatMap_def,Shuffle.mark,WordTurn.compose]
  simp only [List.map_flatten,List.prod_flatten,List.map_ofFn]
  rfl

def tuples (S : Finset (Word A n)) (k : ℕ) : Finset (Word A (k*n)) :=
  Finset.univ.image (fun w : Fin k → S => Layer.join (Subtype.val ∘ w))

def assemble (S : Finset (Word A n)) (w : Fin k → S) : tuples S k :=
  ⟨Layer.join (Subtype.val ∘ w),Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩

theorem read_assemble (s : A → RatioMark K) (S : Finset (Word A n)) :
    (readWord s ∘ Subtype.val) ∘ (assemble S (k := k)) =
    WordTurn.compose (fun _ => readWord s ∘ (Subtype.val : S → _)) := by
  funext w
  exact read_join s (Subtype.val ∘ w)
end Bridge
end CutOverlaps.History.Junction
end

/-! Put a finite array of finite word laws on one common alphabet of words. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind
variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

open scoped ENNReal

variable {k : ℕ}

omit [Countable A] in
theorem common (q : Fin k → Measure (Word A n)) (V : Finset (Fin k))
    (sp : ∀ i ∈ V, spreadWords μ u n (q i))
    (other : ∀ i ∉ V, ∃ x, q i = Measure.dirac x)
    (fin : ∀ i, Layer.FiniteLaw (q i)) :
    ∃ S : Finset (Word A n), (∀ i, q i (↑S : Set _)ᶜ = 0) ∧
      (∀ i ∈ V, WordTurn.label μ u (Layer.atoms S (q i)) (readWord s ∘ Subtype.val)) ∧
      ∀ i ∉ V, ∃ x, Layer.atoms S (q i) = Offer.point x := by
  have get (i) : ∃ T : Finset (Word A n), q i (↑T : Set _)ᶜ = 0 ∧
      (i ∈ V → WordTurn.label μ u (Layer.atoms T (q i)) (readWord s ∘ Subtype.val)) := by
    by_cases h : i ∈ V
    · obtain ⟨S,z,l⟩ := sp i h
      exact ⟨S,z,fun _ => l⟩
    obtain ⟨x,e⟩ := other i h
    exact ⟨{x},by simp [e],fun a => False.elim (h a)⟩
  choose T z l using get
  let S := Finset.univ.biUnion T
  have sub (i) : T i ⊆ S := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩
  have h0 i := larger (z i) (sub i)
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => (fin i).1
  refine ⟨S,h0,fun i hi => enlarge (z i) (sub i) (l i hi),?_⟩
  intro i hi
  obtain ⟨x,e⟩ := other i hi
  have hx : x ∈ S := by
    by_contra no
    have a := h0 i
    simp [e,no] at a
  let y : S := ⟨x,hx⟩
  refine ⟨y,?_⟩
  funext a
  have t : x = a.val ↔ y = a := ⟨fun b => Subtype.ext b,fun b => congrArg Subtype.val b⟩
  simp [Layer.atoms,e,Offer.point,measureReal_def,t,Set.indicator,apply_ite ENNReal.toReal]
end Bridge
end CutOverlaps.History.Junction
end

/-! Pointwise transfer of measure domination to the finite carriers. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

open WordTurn Offer
open scoped ENNReal
variable {k : ℕ} {q : Fin k → Measure (Word A n)} [∀ i, IsProbabilityMeasure (q i)]
    {S : Finset (Word A n)} {v : Measure (Word A (k*n))}

theorem kept {C : ℝ≥0∞} (le : v ≤ C • (Measure.pi q).map Layer.join)
    (z : ∀ i, q i (↑S : Set _)ᶜ = 0) :
    v (↑(tuples S k) : Set _)ᶜ = 0 := by
  apply Layer.null_of_out
  intro y hy
  have pos := Layer.dominated_live le hy
  obtain ⟨x,hx,rfl⟩ := Layer.map_live (μ := Measure.pi q) (B := Layer.join) pos
  have each (i) : x i ∈ S :=
    of_not_not (Layer.out_of_null (z i) _ (Layer.pi_live q hx i))
  let w : Fin k → S := fun i => ⟨x i,each i⟩
  exact not_not.mpr (assemble S w).property

theorem assembled_atom (q : Fin k → Measure (Word A n)) [∀ i, IsProbabilityMeasure (q i)]
    (w : Fin k → S) :
    ((Measure.pi q).map Layer.join).real {(assemble S w).val} =
      Offer.product (fun i => Layer.atoms S (q i)) w := by
  have pre : Layer.join ⁻¹' {(assemble S w).val} = {Subtype.val ∘ w} := by
    ext y
    change Layer.join y = Layer.join (Subtype.val ∘ w) ↔ y = Subtype.val ∘ w
    exact Layer.join_inj.eq_iff
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    pre,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  rfl

theorem kept_atoms (le : v ≤ (2:ℝ≥0∞) • (Measure.pi q).map Layer.join)
    (z : ∀ i, q i (↑S : Set _)ᶜ = 0) (y : tuples S k) :
    Layer.atoms (tuples S k) v y ≤
      2 * Offer.image (assemble S) (Offer.product (fun i => Layer.atoms S (q i))) y := by
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (show y.val ∈ tuples S k from y.property)
  have e : assemble S w = y := Subtype.ext hw
  subst y
  have b := ENNReal.toReal_mono (by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) (le {(assemble S w).val})
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,
    ←measureReal_def,←measureReal_def,assembled_atom] at b
  refine b.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have law := product_law (fun i => Layer.atoms_law (z i))
  unfold Offer.image
  apply le_trans _ (Finset.single_le_sum _ (Finset.mem_univ w))
  · simp
  intro x _
  split
  · exact law.1 x
  exact le_rfl
end Bridge
end CutOverlaps.History.Junction
end

/-! The rotational smoothing step on a countable alphabet. No mixing or independence of the source is needed here. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind
variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

open scoped ENNReal

variable [PreconnectedSpace (CompactTurn.kernel s)]

theorem advance_words (good : Pool.Good μ u t) :
    Layer.Advances (spreadWords μ u) (spreadWords μ t) 20 := by
  intro n k _ _ q V fin sp other many v hv le
  obtain ⟨S,h,label,fix⟩ := common q V sp other fin
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => (fin i).1
  haveI : IsProbabilityMeasure v := hv.1
  let f := fun _ : Fin k => readWord s ∘ (Subtype.val : S → Word A n)
  let b := fun i => Layer.atoms S (q i)
  have sl (i) : slot μ u (b i) (f i) (i ∈ V) := by
    by_cases hi : i ∈ V
    · exact WordTurn.label.slot (label i hi) _
    obtain ⟨x,e⟩ := fix i hi
    unfold b
    rw [e]
    exact WordTurn.fixed hi x (word_mem s x.val)
  obtain ⟨d,U,P,hu,supp,tight⟩ :=
    tighten good f b V many (fun i => Layer.atoms_law (h i)) sl fix
  have eq := read_assemble s S (k := k)
  change WordTurn.support _ (WordTurn.compose (fun _ => readWord s ∘
    (Subtype.val : S → Word A n))) d U P at supp
  rw [←eq] at supp
  have z := kept le h
  refine ⟨tuples S k,z,relabel _ hu supp (Layer.atoms_law z) (kept_atoms le h) ?_⟩
  intro x
  linarith only [(abs_le.mp (tight.close x)).2]

theorem growing [Nonempty A] (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    (a : ℕ → ℝ) (pa : 0 < a 0) (improve : ∀ j, Pool.Good μ (a j) (a (j+1))) :
    ∃ k n : ℕ, 2 ≤ k ∧ 0 < n ∧ ∀ j,
      Nonempty (Layer.Ensemble p (k^(j+1)*n) (spreadWords μ (a (j+1)))) :=
  Layer.geometric p tr pos (P := fun j => spreadWords μ (a j)) (seed tr pos pa)
    (fun j => advance_words (improve j))
end Bridge
end CutOverlaps.History.Junction
end
