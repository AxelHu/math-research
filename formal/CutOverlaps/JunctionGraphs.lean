import CutOverlaps.JunctionClipping
import CutOverlaps.JunctionPacking

/-! A one-block lower bound at a prescribed pair of edges.
Lengths may depend on the target and on the finite edge menu. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

def Lands (p : Law A) (P : List A → Prop) :=
  ∃ c : ℝ, 0 < c ∧ ∀ (r N : ℕ) (F : Finset (Word A r)),
    ∃ (n : ℕ) (h : r ≤ n), N ≤ n ∧ ∀ a ∈ F, ∀ b ∈ F,
      c * Bridge.mass p a * Bridge.mass p b ≤
        (source p n).real {w | edge h w = (a,b) ∧ P (List.ofFn w)}

def Simultaneous (p : Law A) (P : Fin k → List A → Prop) :=
  ∃ t : ℝ, 0 < t ∧ ∀ r, ∃ n : ℕ, 2*r ≤ n ∧ 0 < n ∧
    ∀ T : Set (Word A n), (source p n).real T ≤ t →
      ∃ (l d : List A) (w : Fin k → List A), r ≤ l.length ∧ r ≤ d.length ∧
        (∀ i, P i (w i)) ∧ ∀ σ : Equiv.Perm (Fin k), ∃ v : Word A n,
          v ∉ T ∧ List.ofFn v = l ++ (List.ofFn (w ∘ σ)).flatten ++ d

end CutOverlaps.History.Junction.Layer
end

/-! Weighted power means for finite subprobabilities. The missing
mass is placed at zero. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {u : X → ℝ} {v : Y → ℝ}

def Subprob (u : X → ℝ) := (∀ x, 0 ≤ u x) ∧ ∑ x, u x ≤ 1

def massPi (u : X → ℝ) (x : Fin k → X) := ∏ i, u (x i)

theorem power (hu : Subprob u) (pk : 0 < k) (f : X → ℝ) (nn : ∀ x, 0 ≤ f x) :
    (∑ x, u x * f x)^k ≤ ∑ x, u x * f x ^ k := by
  let a : Option X → ℝ := fun i => i.elim (1 - ∑ x, u x) u
  let g : Option X → ℝ := fun i => i.elim 0 f
  have h (i : Option X) : 0 ≤ a i := by
    cases i
    · exact sub_nonneg.mpr hu.2
    exact hu.1 _
  have z : ∑ i, a i = 1 := by simp [Fintype.sum_option,a]
  have g0 (i : Option X) : g i ∈ Ici 0 := by
    cases i
    · exact le_refl (0:ℝ)
    exact nn _
  have j := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (p := g)
    (fun i _ => h i) z (fun i _ => g0 i)
  simpa [Fintype.sum_option,a,g,smul_eq_mul,zero_pow pk.ne'] using j

theorem product_sum (k : ℕ) (f : X → ℝ) :
    (∑ x, f x)^k = ∑ x : Fin k → X, massPi f x := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,massPi] using
    Fintype.prod_sum (fun (_ : Fin k) (x : X) => f x)

theorem Subprob.pi (hu : Subprob u) (k : ℕ) : Subprob (massPi (k := k) u) := by
  refine ⟨fun _ => Finset.prod_nonneg fun _ _ => hu.1 _,?_⟩
  rw [←product_sum]
  exact pow_le_one₀ (Finset.sum_nonneg (fun _ _ => hu.1 _)) hu.2

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Put all possible lengths in one discrete space, so that a
permutation changes both the words and their length parameters.
Only words of the specified length are used by a block law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

scoped instance listSpace (A : Type*) : MeasurableSpace (List A) := ⊤

scoped instance listSingleton (A : Type*) : MeasurableSingletonClass (List A) :=
  ⟨fun _ => trivial⟩

def spell (p : Law A) (n : ℕ) := (source p n).map List.ofFn

instance spell_prob (p : Law A) (n : ℕ) : IsProbabilityMeasure (spell p n) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem spell_length {w : List A} (live : spell p n {w} ≠ 0) : w.length = n := by
  obtain ⟨v,_,rfl⟩ := map_live (μ := source p n) (B := List.ofFn) live
  exact List.length_ofFn

variable [Nonempty A]

def rim (r : ℕ) (w : List A) : Word A r × Word A r :=
  if h : r ≤ w.length then edge h w.get
  else (fun _ => Classical.arbitrary A, fun _ => Classical.arbitrary A)

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem rim_ofFn (h : r ≤ n) (w : Word A n) : rim r (List.ofFn w) = edge h w := by
  rw [rim,dif_pos (by simpa using h : r ≤ (List.ofFn w).length)]
  apply Prod.ext <;> funext i
  · simp [edge]
  simp only [edge,List.get_ofFn]
  congr 1
  ext
  simp

def category (P : List A → Prop) (a b : Word A r) :=
  {w | rim r w = (a,b) ∧ P w}

theorem category_mass (p : Law A) (h : r ≤ n) (P : List A → Prop) (a b : Word A r) :
    (spell p n).real (category P a b) =
      (source p n).real {w | edge h w = (a,b) ∧ P (List.ofFn w)} := by
  rw [spell,map_measureReal_apply (measurable_of_countable _) (measurable _)]
  congr 1
  ext w
  simp only [mem_preimage,category,mem_setOf_eq,rim_ofFn h]

end CutOverlaps.History.Junction.Layer.Plant
end

/-! The measure of edges of height at least one quarter is
bounded below independently of all sufficiently accurate local
models. Clip the true density once, before choosing the model. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

theorem high_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) (one : (∫ x, f x ∂μ) = 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : X → ℝ, Measurable h → Integrable h μ →
      (∫ x, |h x - f x| ∂μ) ≤ 1/4 → d < μ.real {x | 1/4 ≤ h x} := by
  obtain ⟨M,big,small⟩ := clip_small it nn (by norm_num : (0:ℝ) < 1/4)
  have pos : 0 < M := zero_lt_one.trans_le big
  refine ⟨(1/8)/M,by positivity,?_⟩
  intro h mh ih cost
  let T := {x | 1/4 ≤ h x}
  have mt : MeasurableSet T := measurableSet_le measurable_const mh
  have jt : Integrable (test T) μ := (integrable_const (1:ℝ)).indicator mt
  let a := fun x => |min (f x) M - f x|
  let b := fun x => |h x - f x|
  have ia : Integrable a μ := ((it.inf (integrable_const M)).sub it).abs
  have ib : Integrable b μ := (ih.sub it).abs
  have point (x) : f x ≤ (a x + b x) + (1/4 + M * test T x) := by
    have low : f x - min (f x) M ≤ a x := by rw [←neg_sub]; exact neg_le_abs _
    have err : f x - h x ≤ b x := by rw [←neg_sub]; exact neg_le_abs _
    have nb : 0 ≤ b x := abs_nonneg _
    by_cases high : x ∈ T
    · rw [show test T x = 1 by simp [test,high]]
      linarith only [low,min_le_right (f x) M,nb]
    have lt : h x < 1/4 := lt_of_not_ge high
    rw [show test T x = 0 by simp [test,high]]
    linarith only [low,err,lt,min_le_left (f x) M]
  have mc : Integrable (fun x => M * test T x) μ := jt.const_mul M
  have ic : Integrable (fun _ => (1/4:ℝ)) μ := integrable_const _
  have le := integral_mono it ((ia.add ib).add (ic.add mc)) point
  rw [one,integral_add' (ia.add ib) (ic.add mc),integral_add' ia ib,integral_add' ic mc,
    integral_const,probReal_univ,one_smul,integral_const_mul,
    show (∫ x, test T x ∂μ) = μ.real T from integral_indicator_one mt] at le
  apply (div_lt_iff₀ pos).mpr
  change (1/8:ℝ) < μ.real T * M
  change (∫ x, a x ∂μ) ≤ 1/4 at small
  change (∫ x, b x ∂μ) ≤ 1/4 at cost
  linarith

def strong (z : Seam p r ε) (u v : Word A r) := 1/4 ≤ z.h u v

theorem uniform (p : Law A) :
    ∃ d : ℝ, 0 < d ∧ ∀ {r ε} (z : Seam p r ε), ε ≤ 1/4 →
      d < (joint p.μ 0).real {x | strong z (collar r x).1 (collar r x).2} := by
  let Q := joint p.μ 0
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    (measurable_splice _).aemeasurable
  let f := fun x => (p.μ.rnDeriv Q x).toReal
  have one : (∫ x, f x ∂Q) = 1 := by
    simpa [f] using integral_toReal_rnDeriv_mul (f := fun _ => (1:ℝ)) p.ac
  obtain ⟨d,pd,high⟩ := high_mass (rn_integrable p.μ Q) (fun _ => ENNReal.toReal_nonneg) one
  refine ⟨d,pd,?_⟩
  intro r ε z small
  let H := fun x => z.h (collar r x).1 (collar r x).2
  have m : Measurable H := (measurable_of_countable (Function.uncurry z.h)).comp (collar_m _)
  exact high H m (Seam.bound_int m (fun _ => z.nn _ _) (fun _ => z.high _ _))
    (z.error.trans small)

end CutOverlaps.History.Junction.Layer.Plant
end

/-! The weighted density of a complete bipartite pattern is at
least the single-edge density raised to its number of edges. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {u : X → ℝ} {v : Y → ℝ}

def density (u : X → ℝ) (v : Y → ℝ) (R : X → Y → Prop) :=
  ∑ x, ∑ y, if R x y then u x * v y else 0

theorem density_nonneg (hu : Subprob u) (hv : Subprob v) (R : X → Y → Prop) :
    0 ≤ density u v R := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg (mul_nonneg (hu.1 _) (hv.1 _)) le_rfl

theorem density_flip (u : X → ℝ) (v : Y → ℝ) (R : X → Y → Prop) :
    density u v R = density v u (fun y x => R x y) := by
  unfold density
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem stars (hu : Subprob u) (hv : Subprob v) (R : X → Y → Prop) (pk : 0 < k) :
    density u v R ^ k ≤ density u (massPi (k := k) v) (fun x y => ∀ i, R x (y i)) := by
  let f x := ∑ y, if R x y then v y else 0
  have nn (x) : 0 ≤ f x := Finset.sum_nonneg fun y _ => ite_nonneg (hv.1 y) le_rfl
  have h : density u v R = ∑ x, u x * f x := by
    simp only [density,f,Finset.mul_sum,mul_ite,mul_zero]
  rw [h]
  apply (power hu pk f nn).trans_eq
  unfold density
  apply Finset.sum_congr rfl
  intro x _
  unfold f
  rw [product_sum,Finset.mul_sum]
  simp only [massPi,Finset.prod_ite_zero,Finset.mem_univ,forall_const,mul_ite,mul_zero]

theorem complete (hu : Subprob u) (hv : Subprob v) (R : X → Y → Prop) (pk : 0 < k) :
    density u v R ^ (k*k) ≤
      density (massPi (k := k) u) (massPi (k := k) v)
        (fun x y => ∀ i j, R (x i) (y j)) := by
  rw [pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg (density_nonneg hu hv R) k) (stars hu hv R pk) k).trans
  rw [density_flip u,density_flip (massPi u)]
  exact stars (hv.pi k) hu (fun y x => ∀ i, R x (y i)) pk

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Read words of prescribed, possibly unequal lengths in order. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

def tail {X : Type*} (L : Fin (k+1) → X) : Fin k → X := fun i => L i.succ

def offset (L : Fin k → ℕ) (i : Fin k) := ∑ j, if j < i then L j else 0

def pieces (L : Fin k → ℕ) (x : Path A) : Fin k → List A :=
  fun i => List.ofFn (block (offset L i) (L i) x)

theorem pieces_m (L : Fin k → ℕ) : Measurable (pieces (A := A) L) :=
  measurable_pi_lambda _ fun i =>
    (measurable_of_countable (List.ofFn (n := L i))).comp (measurable_block _ _)

variable (L : Fin (k+1) → ℕ)

theorem offset_zero : offset L 0 = 0 := by simp [offset]

theorem offset_succ (i : Fin k) : offset L i.succ = L 0 + offset (tail L) i := by
  rw [offset,Fin.sum_univ_succ]
  simp [offset,tail]

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

theorem pieces_succ (x : Path A) :
    pieces L x = Fin.cons (List.ofFn (block 0 (L 0) x))
      (pieces (tail L) (shift (L 0) x)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [pieces,offset_zero]
  | succ i =>
    simp only [pieces,Fin.cons_succ,offset_succ,tail]
    congr 1
    funext j
    simp only [block,shift]
    congr 1
    push_cast
    ring

theorem pieces_splice (L : Fin k → ℕ) (x y : Path A) :
    pieces L (splice 0 (x,y)) = pieces L y := by
  funext i
  unfold pieces
  congr 1

theorem flatten_pieces (L : Fin k → ℕ) (x : Path A) :
    (List.ofFn (pieces L x)).flatten = List.ofFn (block 0 (∑ i, L i) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pieces_succ,List.ofFn_cons,List.flatten_cons,ih,Fin.sum_univ_succ,List.ofFn_add]
    congr 1
    congr 1
    funext i
    simp only [block,shift,tail,Fin.val_natAdd]
    congr 1
    push_cast
    ring

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Finite sets of actual words realize the single-edge density
bound. Marginals here are the original subprobabilities. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

theorem pair_mass {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : X → Y → Set Ω)
    (m : ∀ x y, MeasurableSet (B x y))
    (dis : ∀ x y x' y' w, w ∈ B x y → w ∈ B x' y' → x = x' ∧ y = y') :
    μ.real (⋃ i : X × Y, B i.1 i.2) = ∑ x, ∑ y, μ.real (B x y) := by
  have d : Pairwise (Function.onFun Disjoint fun i : X × Y => B i.1 i.2) := by
    intro i j ne
    apply disjoint_left.mpr
    intro w hi hj
    obtain ⟨a,b⟩ := dis _ _ _ _ _ hi hj
    exact ne (Prod.ext a b)
  rw [measureReal_iUnion_fintype d (fun _ => m _ _),Fintype.sum_prod_type]

def corner (a b : Word A r) := {x | collar r x = (a,b)}

omit [Countable A] in
theorem corner_m (a b : Word A r) : MeasurableSet (corner a b) :=
  (collar_m r) (measurableSet_singleton _)

omit [Countable A] in
theorem corner_mass (p : Law A) (a b : Word A r) :
    (joint p.μ 0).real (corner a b) = mass p a * mass p b := by
  have eq : splice 0 ⁻¹' corner a b =
      (shift (-(r:ℤ)) ⁻¹' {x | block 0 r x = a}) ×ˢ {y | block 0 r y = b} := by
    ext ⟨x,y⟩
    simp only [corner,mem_preimage,mem_setOf_eq,collar_splice,Prod.mk.injEq,mem_prod]
    rfl
  rw [joint,map_measureReal_apply (measurable_splice _) (corner_m _ _),eq,
    measureReal_prod_prod,(p.moves_back r).measureReal_preimage (letters_m a).nullMeasurableSet]
  rfl

def weight (p : Law A) (F : Finset (Word A r)) (i : F) := mass p i.val

omit [Countable A] in
theorem subprob (p : Law A) (F : Finset (Word A r)) : Subprob (weight p F) := by
  have eq (i : F) : weight p F i = (source p r).real {i.val} := by
    rw [source,map_measureReal_apply (measurable_block _ _) (measurableSet_singleton _)]
    rfl
  have dis : Pairwise (Function.onFun Disjoint fun i : F => ({i.val} : Set (Word A r))) :=
    fun _ _ h => disjoint_singleton.mpr (fun e => h (Subtype.ext e))
  refine ⟨fun _ => mass_nn _ _,?_⟩
  simp only [eq]
  rw [←measureReal_iUnion_fintype dis (fun _ => measurableSet_singleton _)]
  exact measureReal_le_one

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Large finite subgraphs of the high-density relation. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable (z : Seam p r ε)

def cell (a b : Word A r) : Set (Path A) :=
  if strong z a b then corner a b else ∅

def square (F : Finset (Word A r)) := ⋃ i : F × F, cell z i.1.val i.2.val

def linked (F : Finset (Word A r)) (a b : F) := strong z a.val b.val

omit [Countable A] in
theorem square_mass (F : Finset (Word A r)) :
    (joint p.μ 0).real (square z F) = density (weight p F) (weight p F) (linked z F) := by
  let B := fun a b : F => cell z a.val b.val
  have m (a b : F) : MeasurableSet (B a b) := by
    unfold B cell
    split
    · exact corner_m _ _
    exact MeasurableSet.empty
  have e (a b : F) (w : Path A) (h : w ∈ B a b) : collar r w = (a.val,b.val) := by
    unfold B cell at h
    split at h
    · exact h
    contradiction
  have dis (a b c d : F) (w) (h : w ∈ B a b) (h' : w ∈ B c d) : a = c ∧ b = d := by
    obtain ⟨x,y⟩ := Prod.mk.inj ((e a b w h).symm.trans (e c d w h'))
    exact ⟨Subtype.ext x,Subtype.ext y⟩
  apply (pair_mass _ B m dis).trans
  unfold density
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : strong z a.val b.val <;> simp [B,cell,linked,h,corner_mass,weight]

theorem finite_graph (high :
    d < (joint p.μ 0).real {x | strong z (collar r x).1 (collar r x).2}) :
    ∃ F : Finset (Word A r), d < density (weight p F) (weight p F) (linked z F) := by
  have mono : Monotone (square z) := by
    intro F G h w hw
    obtain ⟨i,e⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨(⟨i.1.val,h i.1.property⟩,⟨i.2.val,h i.2.property⟩),e⟩
  have sub : {x | strong z (collar r x).1 (collar r x).2} ⊆ ⋃ F, square z F := by
    intro x hx
    let F : Finset (Word A r) := {(collar r x).1,(collar r x).2}
    apply mem_iUnion.mpr
    refine ⟨F,mem_iUnion.mpr ⟨(⟨(collar r x).1,by simp [F]⟩,⟨(collar r x).2,by simp [F]⟩),?_⟩⟩
    change x ∈ cell z (collar r x).1 (collar r x).2
    change strong z (collar r x).1 (collar r x).2 at hx
    rw [cell,if_pos hx]
    exact rfl
  let Q := joint p.μ 0
  have lim := tendsto_measure_iUnion_atTop (μ := Q) mono
  have lt : d < Q.real (⋃ F, square z F) := high.trans_le (measureReal_mono sub)
  obtain ⟨F,big⟩ := (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).eventually_const_lt lt).exists
  exact ⟨F,lt_of_lt_of_eq big (square_mass z F)⟩

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Cylinders in the independent word law. The first graph
variable records final edges and the second records initial
edges. Including self-pairs makes the event symmetric. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable [Nonempty A]

variable (z : Seam p r ε) (P : Fin k → List A → Prop)
variable (F : Finset (Word A r)) (L : Fin k → ℕ) (c : Fin k → ℝ)

def independent (p : Law A) (L : Fin k → ℕ) :=
  Measure.pi (fun i => spell p (L i))

omit [Nonempty A] in
instance independent_prob (p : Law A) (L : Fin k → ℕ) :
    IsProbabilityMeasure (independent p L) := by unfold independent; infer_instance

def completeEdges (w : Fin k → List A) :=
  ∀ i j, strong z (rim r (w i)).2 (rim r (w j)).1

def fits := {w : Fin k → List A | (∀ i, P i (w i)) ∧ completeEdges z w}

def box (x y : Fin k → F) : Set (Fin k → List A) :=
  if ∀ i j, linked z F (x i) (y j) then
    univ.pi (fun i => category (P i) (y i).val (x i).val) else ∅

omit [Countable A] [MeasurableSingletonClass A] in
theorem in_box {x y : Fin k → F} {w : Fin k → List A} (hw : w ∈ box z P F x y) :
    w ∈ fits z P ∧ ∀ i, rim r (w i) = ((y i).val,(x i).val) := by
  unfold box at hw
  split at hw
  next h =>
    have e (i) : rim r (w i) = ((y i).val,(x i).val) := (hw i (mem_univ _)).1
    refine ⟨⟨fun i => (hw i (mem_univ _)).2,?_⟩,e⟩
    intro i j
    rw [e,e]
    exact h i j
  contradiction

omit [Countable A] [MeasurableSingletonClass A] in
theorem box_disjoint (x y x' y' : Fin k → F) (w : Fin k → List A)
    (hw : w ∈ box z P F x y) (hw' : w ∈ box z P F x' y') : x = x' ∧ y = y' := by
  have e := (in_box z P F hw).2
  have u := (in_box z P F hw').2
  have v (i) := Prod.mk.inj ((e i).symm.trans (u i))
  exact ⟨funext fun i => Subtype.ext (v i).2,funext fun i => Subtype.ext (v i).1⟩

def Offers (p : Law A) :=
  ∀ i, ∀ a ∈ F, ∀ b ∈ F,
    c i * mass p a * mass p b ≤ (spell p (L i)).real (category (P i) a b)

theorem box_cost (hc : ∀ i, 0 < c i) (ok : Offers P F L c p)
    (x y : Fin k → F) :
    (∏ i, c i) * (if ∀ i j, linked z F (x i) (y j) then
       massPi (weight p F) x * massPi (weight p F) y else 0) ≤
      (independent p L).real (box z P F x y) := by
  unfold box
  split
  next h =>
    rw [independent,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    unfold massPi
    rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · exact fun i _ => mul_nonneg (hc i).le
        (mul_nonneg ((subprob p F).1 _) ((subprob p F).1 _))
    intro i _
    rw [mul_comm (weight p F (x i)),←mul_assoc]
    exact ok i _ (y i).property _ (x i).property
  simp

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Permutation invariance of the experiment when the length
parameters move with the corresponding words. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

theorem reorder (p : Law A) (L : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun w => w ∘ σ) (independent p L) (independent p (L ∘ σ)) := by
  exact (measurePreserving_piCongrLeft (fun i => spell p (L i)) σ).symm

omit [Countable A] [MeasurableSingletonClass A] in
theorem perm_edges [Nonempty A] {z : Seam p r ε} {w : Fin k → List A}
    (ok : completeEdges z w) (σ : Equiv.Perm (Fin k)) : completeEdges z (w ∘ σ) :=
  fun i j => ok (σ i) (σ j)

theorem lengths {L : Fin k → ℕ} {w : Fin k → List A} (live : independent p L {w} ≠ 0) :
    ∀ i, (w i).length = L i := fun i =>
  spell_length (pi_live (fun j => spell p (L j)) live i)

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Tests supported on complete-edge tuples remain so when the
first independent block is averaged out. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable [Nonempty A]

variable {z : Seam p r ε} {G : (Fin (k+1) → List A) → ℝ}

structure Funded (z : Seam p r ε) (G : (Fin k → List A) → ℝ) : Prop where
  unit : UnitTest G
  edges : ∀ w, G w ≠ 0 → completeEdges z w

def project (p : Law A) (n : ℕ) (G : (Fin (k+1) → List A) → ℝ) (w : Fin k → List A) :=
  ∫ a, G (Fin.cons a w) ∂spell p n

theorem Funded.projected (h : Funded z G) (n : ℕ) : Funded z (project p n G) := by
  refine ⟨fun w => UnitTest.mean (F := fun a => G (Fin.cons a w)) (fun _ => h.unit _)
    (spell p n),?_⟩
  intro w live
  obtain ⟨a,ha⟩ : ∃ a, G (Fin.cons a w) ≠ 0 := by
    by_contra! zero
    exact live (by simp [project,zero])
  intro i j
  simpa only [Fin.cons_succ] using h.edges _ ha i.succ j.succ

omit [Nonempty A] in
theorem project_mean (p : Law A) (L : Fin (k+1) → ℕ) (g : UnitTest G) :
    (∫ w, G w ∂independent p L) =
      ∫ w, project p (L 0) G w ∂independent p (tail L) :=
  pi_tail (fun i => spell p (L i)) g

omit [Countable A] [MeasurableSingletonClass A] in
theorem Funded.pays {G : (Fin (k+1+1) → List A) → ℝ} (h : Funded z G)
    (a : List A) (w : Fin (k+1) → List A) :
    1/4 * G (Fin.cons a w) ≤
      z.h (rim r a).2 (rim r (w 0)).1 * G (Fin.cons a w) := by
  by_cases zero : G (Fin.cons a w) = 0
  · simp [zero]
  refine mul_le_mul_of_nonneg_right ?_ (h.unit _).1
  simpa only [Fin.cons_zero,Fin.cons_succ,strong] using h.edges _ zero 0 (Fin.succ 0)

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Uniform supply of tuples whose every ordered junction has
positive model density. Block lengths need not coincide. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable [Nonempty A]

variable (z : Seam p r ε) (P : Fin k → List A → Prop)
variable (F : Finset (Word A r)) (L : Fin k → ℕ) (c : Fin k → ℝ)

theorem box_sum (hc : ∀ i, 0 < c i) (ok : Offers P F L c p) :
    (∏ i, c i) * density (massPi (k := k) (weight p F))
      (massPi (k := k) (weight p F)) (fun x y => ∀ i j, linked z F (x i) (y j)) ≤
    (independent p L).real (fits z P) := by
  let U := ⋃ i : (Fin k → F) × (Fin k → F), box z P F i.1 i.2
  have sub : U ⊆ fits z P := by
    intro w hw
    obtain ⟨_,hi⟩ := mem_iUnion.mp hw
    exact (in_box z P F hi).1
  apply le_trans _ (measureReal_mono (μ := independent p L) sub)
  unfold U
  rw [pair_mass _ _ (fun _ _ => measurable _) (box_disjoint z P F)]
  unfold density
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases h : ∀ i j, linked z F (x i) (y j)
  · simpa only [if_pos h] using box_cost z P F L c hc ok x y
  simpa only [if_neg h] using box_cost z P F L c hc ok x y

theorem supply (p : Law A) (pk : 0 < k) (hp : ∀ i, Lands p (P i)) :
    ∃ η : ℝ, 0 < η ∧ ∀ {r ε} (z : Seam p r ε), ε ≤ 1/4 → ∀ N : ℕ,
      ∃ L : Fin k → ℕ, (∀ i, r ≤ L i) ∧ (∀ i, N ≤ L i) ∧
        η ≤ (independent p L).real (fits z P) := by
  unfold Lands at hp
  choose c hc pick using hp
  obtain ⟨d,pd,high⟩ := uniform p
  have pc : 0 < ∏ i, c i := Finset.prod_pos fun _ _ => hc _
  refine ⟨(∏ i, c i) * d^(k*k),mul_pos pc (pow_pos pd _),?_⟩
  intro r ε z small N
  obtain ⟨F,big⟩ := finite_graph z (high z small)
  choose L width length price using fun i => pick i r N F
  have ok : Offers P F L c p := by
    intro i a ha b hb
    rw [category_mass p (width i)]
    exact price i a ha b hb
  refine ⟨L,width,length,?_⟩
  apply le_trans _ (box_sum z P F L c hc ok)
  apply mul_le_mul_of_nonneg_left _ pc.le
  exact (pow_le_pow_left₀ pd.le big.le _).trans
    (complete (subprob p F) (subprob p F) (linked z F) pk)

end CutOverlaps.History.Junction.Layer.Plant
end
