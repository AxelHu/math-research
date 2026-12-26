import CutOverlaps.ConformalGridUpper
import Mathlib.MeasureTheory.Measure.Support

/-! Uniform asymptotic approximation by regular costs preserves
regularity. The estimate is at the level of each spelling. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

theorem regular_limit (F : Charge A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : Charge A, Regular (per G) ∧
      ∀ᶠ n in atTop, ∀ w, |F n w - G n w| ≤ (n:ℝ)*ε) :
    Regular (per F) := by
  rw [←condition_iff]
  intro ε he
  have e : 0 < ε/3 := by positivity
  obtain ⟨G,hG,close⟩ := h _ e
  filter_upwards [close,(condition_iff G).mpr hG _ e,eventually_gt_atTop 0] with m b t pm
  filter_upwards [(high pm).eventually close,t] with j a c
  intro x
  have l := a (block 0 (j*m) x)
  have z := c x
  have s : |(∑ i ∈ Finset.range j, F m (block (i*m) m x)) -
      ∑ i ∈ Finset.range j, G m (block (i*m) m x)| ≤ j*(m*(ε/3)) := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_card_nsmul _ _ _ (fun _ _ => b _)).trans_eq
      (by rw [Finset.card_range,nsmul_eq_mul])
  unfold discrepancy at z ⊢
  push_cast at l z ⊢
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp l,abs_le.mp z,abs_le.mp s])

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Sliding windows on a finite spelling. Values at the last m
letters may be arbitrary extensions. They cost a bounded error. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

def read (f : Charge A) (w : List A) := f w.length w.get

theorem read_ofFn (f : Charge A) (w : Word A n) : read f (List.ofFn w) = f n w := by
  suffices h : ∀ (x : List A) (a : ℕ) (v : Word A a), x = List.ofFn v → read f x = f a v from
    h _ _ w rfl
  intro x a v h
  have l : x.length = a := by simp [h]
  subst a
  have e : x.get = v := List.ofFn_injective ((List.ofFn_get x).trans h)
  rw [read,e]

theorem edge {F G : ℕ → ℝ} {D : ℝ} (nn : 0 ≤ D) (b : ∀ i, |F i| ≤ D)
    (c : ∀ i, |G i| ≤ D) (h : ∀ i, i+m ≤ n → F i = G i) :
    |(∑ i ∈ Finset.range n, F i) - ∑ i ∈ Finset.range n, G i| ≤ m*(2*D) := by
  let k := n-m
  let l := n-k
  have e : n = k+l := by unfold l k; omega
  have le : l ≤ m := by unfold l k; omega
  have eq : ∑ i ∈ Finset.range k, F i = ∑ i ∈ Finset.range k, G i :=
    Finset.sum_congr rfl fun i hi => h i (by have := Finset.mem_range.mp hi; unfold k at *; omega)
  rw [e,Finset.sum_range_add,Finset.sum_range_add,eq,add_sub_add_left_eq_sub,
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h' (i) : |F (k+i) - G (k+i)| ≤ 2*D := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (b _) (c _))
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h' i)).trans
  rw [Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)

variable [Nonempty A]

def pane (m : ℕ) (v : List A) := block 0 m (MobiusOverlaps.Cuts.extend v.get)

theorem pane_read {v : List A} (h : m ≤ v.length) (i : Fin m) :
    pane m v i = v[i.val]'(i.isLt.trans_le h) := by
  have e := congrFun (read_extend v.get) ⟨i.val,i.isLt.trans_le h⟩
  exact e

theorem pane_append {v : List A} (h : m ≤ v.length) (w : List A) :
    pane m (v++w) = pane m v := by
  funext i
  rw [pane_read (by simp; omega),pane_read h,List.getElem_append_left (i.isLt.trans_le h)]

theorem pane_block {v : List A} (i : ℕ) (h : i+m ≤ v.length)
    (x : Path A) (e : block 0 v.length x = v.get) :
    pane m (v.drop i) = block i m x := by
  funext t
  rw [pane_read (by simp; omega),List.getElem_drop]
  have p := congrFun e ⟨i+t.val,by omega⟩
  simpa only [block,Nat.cast_zero,zero_add,Nat.cast_add,List.get_eq_getElem] using p.symm

def scan (F : Word A m → ℝ) (v : List A) :=
  ∑ i ∈ Finset.range v.length, F (pane m (v.drop i))

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! A finite code with genuinely variable word lengths. Prefix
freeness is imposed on spellings alone. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

structure Code (A I : Type*) where
  spell : I → List A
  long : ∀ i, 0 < (spell i).length
  unique : ∀ i j, spell i <+: spell j → i = j

namespace Code

variable (C : Code A I)

def pack (w : Word I n) := (List.ofFn w).flatMap C.spell

theorem merge {w : Path I} :
    C.pack (block 0 (m+n) w) = C.pack (block 0 m w) ++ C.pack (block m n w) := by
  unfold pack
  rw [List.ofFn_add,List.flatMap_append]
  congr 3
  funext i
  simp [block]

theorem length_lower (w : Word I n) : n ≤ (C.pack w).length := by
  have h (v : List I) : v.length ≤ (v.flatMap C.spell).length := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.flatMap_cons,List.length_cons,List.length_append]
      have := C.long i
      omega
  simpa only [pack,List.length_ofFn] using h (List.ofFn w)

theorem lengths [Fintype I] :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, ∀ w : Word I n, (C.pack w).length ≤ n*L := by
  obtain ⟨k,hk⟩ := (finite_range (fun i => (C.spell i).length)).bddAbove
  have h (v : List I) : (v.flatMap C.spell).length ≤ v.length*(k+1) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul]
      have a : (C.spell i).length ≤ k := hk (mem_range_self _)
      omega
  exact ⟨k+1,Nat.succ_pos _,fun _ w => by simpa only [List.length_ofFn] using h (List.ofFn w)⟩

theorem decode {x y : List I} (len : x.length = y.length)
    (rel : x.flatMap C.spell <+: y.flatMap C.spell) : x = y := by
  induction x generalizing y with
  | nil => simpa using len.symm
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons j y =>
      rw [List.flatMap_cons,List.flatMap_cons] at rel
      have a : C.spell i <+: C.spell j ++ y.flatMap C.spell :=
        (List.prefix_append _ _).trans rel
      have e : i = j := (List.prefix_or_prefix_of_prefix a (List.prefix_append _ _)).elim
        (C.unique _ _) (fun l => (C.unique _ _ l).symm)
      subst j
      obtain ⟨v,hv⟩ := rel
      rw [List.append_assoc] at hv
      exact congrArg _ (ih (Nat.succ.inj len) ⟨v,List.append_cancel_left hv⟩)

theorem distinct {w v : Word I n} (h : C.pack w <+: C.pack v) : w = v :=
  List.ofFn_injective (C.decode (by simp) h)

end Code
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Sliding finite windows have bounded concatenation defect.
Read them at arbitrary code boundaries, without an initial phase law. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable [Nonempty A] (F : Word A m → ℝ) {D : ℝ}
    (nn : 0 ≤ D) (b : ∀ i, |F i| ≤ D)
include nn b

theorem scan_append (v w : List A) :
    |scan F (v++w) - scan F v - scan F w| ≤ m*(2*D) := by
  have h (i) : (v++w).drop (v.length+i) = w.drop i := by
    rw [←List.drop_drop,List.drop_left]
  unfold scan
  rw [List.length_append,Finset.sum_range_add]
  simp only [h]
  rw [add_sub_right_comm,add_sub_cancel_right]
  exact edge nn (fun _ => b _) (fun _ => b _) fun i hi => by
    rw [List.drop_append_of_le_length (by omega),pane_append (by simp; omega)]

theorem scan_agrees (v : List A) (x : Path A) (e : block 0 v.length x = v.get) :
    |scan F v - ∑ i ∈ Finset.range v.length, F (block i m x)| ≤ m*(2*D) :=
  edge nn (fun _ => b _) (fun _ => b _) fun i hi => congrArg F (pane_block i hi x e)

def packed (C : Code A I) : Charge I := fun _ w => scan F (C.pack w)

theorem scan_regular (C : Code A I) : Regular (per (packed F C)) := by
  refine Almost.regular ?_ (show 0 ≤ (m:ℝ)*(2*D) by positivity)
  intro n k x
  unfold packed
  rw [C.merge]
  exact scan_append F nn b _ _

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! An incomplete code has some inputs with no decoding. The
readout records all cylinder indicators and is a unit vector on
a successful decode. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

def hit (v : List A) : Set (ℕ → A) := {x | firstWord v.length x = v.get}

theorem begins {x : ℕ → A} {v : List A} (h : x ∈ hit v) {n : ℕ} (le : v.length ≤ n) :
    v <+: List.ofFn (firstWord n x) := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp [le])
  intro i hi hi'
  rw [List.getElem_take,List.getElem_ofFn]
  exact (congrFun (show firstWord v.length x = v.get from h) ⟨i,hi⟩).symm

theorem known [MeasurableSpace A] [MeasurableSingletonClass A] (v : List A) :
    MeasurableSet (hit v) :=
  (first_measurable _) (measurableSet_singleton v.get)

def flag (w : Word I n) (i : Word I n) : ℝ := if i=w then 1 else 0

theorem flag_inj : Function.Injective (flag (I := I) (n := n)) := by
  intro i j e
  have h := congrFun e i
  by_contra ne
  simp [flag,ne] at h

namespace Code
variable (C : Code A I)

def decoder (n : ℕ) (x : ℕ → A) (w : Word I n) :=
  (hit (C.pack w)).indicator (fun _ => (1:ℝ)) x

theorem decoder_meas [MeasurableSpace A] [MeasurableSingletonClass A] (n : ℕ) :
    Measurable (C.decoder n) :=
  measurable_pi_lambda _ fun _ => measurable_const.indicator (known _)

theorem disjoint {x : ℕ → A} {w u : Word I n}
    (hw : x ∈ hit (C.pack w)) (hu : x ∈ hit (C.pack u)) : w = u := by
  have h := List.prefix_or_prefix_of_prefix
    (begins hw (le_max_left _ (C.pack u).length)) (begins hu (le_max_right _ _))
  exact h.elim C.distinct (fun e => (C.distinct e).symm)

theorem decoder_eq {x : ℕ → A} {w : Word I n} :
    C.decoder n x = flag w ↔ x ∈ hit (C.pack w) := by
  constructor
  · intro e
    by_contra bad
    have k := congrFun e w
    simp [decoder,bad,flag] at k
  intro h
  funext v
  by_cases e : v=w
  · subst v
    simp [decoder,flag,h]
  have bad : x ∉ hit (C.pack v) := fun a => e (C.disjoint a h)
  simp [decoder,flag,e,bad]

end Code
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Almost-sure one-sided estimates for the sliding cost under
any ergodic law. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (ν : Stat A) (erg : Ergodic (shift 1) ν.μ)

include erg in
omit [Nonempty A] in
theorem slide_bound (F : Word A m → ℝ) {a : ℝ}
    (lt : mean (Spectrum.window ν m) F < a) :
    ∀ᵐ x ∂ν.μ, ∀ᶠ n in atTop,
      ∑ i ∈ Finset.range n, F (block i m x) ≤ n*a := by
  let g := fun x : Path A => -F (block 0 m x)
  obtain ⟨D,h⟩ := (finite_range (fun w => -F w)).bddAbove
  have cap (x) : g x ≤ D := h (mem_range_self _)
  have low : -a < ∫ x, g x ∂ν.μ := by
    rw [show g = fun x => -F (block 0 m x) from rfl,integral_neg,←segment_mean]
    exact neg_lt_neg lt
  have mg : Measurable g := ((measurable_of_finite F).comp (measurable_block _ _)).neg
  have high := Drift.point_lower erg mg (integrable_block ν.μ 0 F).neg cap low
  filter_upwards [high] with x hx
  filter_upwards [hx] with n hn
  rw [Drift.path_total] at hn
  have e (i : ℕ) : block 0 m (shift i x) = block i m x := by
    funext k
    simp [block,shift,add_comm]
  simpa only [g,e,mul_neg,Finset.sum_neg_distrib,
    neg_le_neg_iff] using hn

include erg in
theorem pointwise (f : Charge A) (r : Regular (per f)) {a : ℝ}
    (lt : charge (per f) ν < a) :
    ∀ᵐ x ∂ν.μ, ∀ᶠ n in atTop, f n (block 0 n x) ≤ n*a := by
  let ε := (a-charge (per f) ν)/3
  have pe : 0 < ε := div_pos (sub_pos.mpr lt) (by norm_num)
  obtain ⟨m,ready,small⟩ := ((cyclic f r pe).and
    ((r.tends ν).eventually_lt_const (lt_add_of_pos_right _ pe))).exists
  let F := per f m
  obtain ⟨D,h⟩ := (finite_range (fun w => |F w|)).bddAbove
  have b (w) : |F w| ≤ D := h (mem_range_self _)
  have nn := (abs_nonneg _).trans (b (Classical.arbitrary _))
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (m*(2*D)/ε))
  filter_upwards [slide_bound ν erg F small] with x hx
  filter_upwards [hx,ready,eventually_gt_atTop 0,big] with n hn u pn cost
  let v := block 0 n x
  have same (i) (hi : i+m ≤ n) :
      F (block i m (repeatPath pn v)) = F (block i m x) := by
    apply congrArg F
    funext t
    have p := congrFun (repeatPath_block pn v) ⟨i+t.val,by omega⟩
    simpa only [v,block,Nat.cast_zero,zero_add,Nat.cast_add] using p
  have e := edge nn (fun i => b (block i m (repeatPath pn v))) (fun i => b (block i m x)) same
  have g := (abs_le.mp (u pn v)).2
  have large := (div_le_iff₀ pe).mp cost
  unfold F at e hn
  unfold ε at hn large
  unfold ε at g
  change f n v ≤ _
  linarith only [g,(abs_le.mp e).2,hn,large]

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! The LS property passes through arbitrary finite non-erasing
substitutions. This also treats incomplete prefix codes. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable [Fintype I]

namespace Code
variable (C : Code A I)

def induced (f : Charge A) : Charge I := fun _ w => read f (C.pack w)

theorem regular (f : Charge A) (r : Regular (per f)) :
    Regular (per (C.induced f)) := by
  apply regular_limit
  intro ε he
  obtain ⟨L,pl,bound⟩ := C.lengths
  have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr pl
  let δ := ε/2/L
  have pd : 0 < δ := div_pos (half_pos he) lp
  obtain ⟨m,good⟩ := (cyclic f r pd).exists
  obtain ⟨D,hD⟩ := (finite_range (fun w => |per f m w|)).bddAbove
  have b (w) : |per f m w| ≤ D := hD (mem_range_self _)
  have nn := (abs_nonneg _).trans (b (Classical.arbitrary _))
  refine ⟨packed (per f m) C,scan_regular _ nn b C,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp good
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((m:ℝ)*(2*D)/(ε/2)))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,big] with n hn pn low
  intro w
  let v := C.pack w
  have pv := pn.trans_le (C.length_lower w)
  have a := hN _ (hn.trans (C.length_lower w)) pv v.get
  have y := scan_agrees (per f m) nn b v _ (repeatPath_block pv v.get)
  rw [abs_sub_comm] at y
  have le : (v.length:ℝ) ≤ n*L := by exact_mod_cast bound n w
  have price : v.length*δ ≤ n*(ε/2) :=
    (mul_le_mul_of_nonneg_right le pd.le).trans_eq (by unfold δ; field_simp)
  exact (abs_sub_le _ _ _).trans
    ((add_le_add a y).trans (by linarith only [price,(div_le_iff₀ (half_pos he)).mp low]))

end Code
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! A ball mass bound on a restricted law suffices, provided that
large balls for the full law are typical at the same scale.
Exchange centre and neighbour before taking an upper bound. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

open Metric
variable {E X : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
variable [SecondCountableTopology E] [MeasurableSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {Z : X → E}
variable {D a b d s v R M : ℝ}

theorem intersect_ball (mZ : Measurable Z) {G : Set X} (mG : MeasurableSet G)
    (enough : 1/2 ≤ μ.real G) (pa : 0 < a)
    (lower : ∀ x ∈ G, a ≤ (μ.map Z).real (ball (Z x) R))
    (upper : ∀ y, μ.real {x | x ∈ G ∧ dist (Z x) (Z y) < R} ≤ b) :
    1/2*a ≤ b := by
  let B := {z : X × X | z.1 ∈ G ∧ dist (Z z.1) (Z z.2) < R}
  have mB : MeasurableSet B := (measurable_fst mG).inter
    (measurableSet_lt ((mZ.comp measurable_fst).dist (mZ.comp measurable_snd)) measurable_const)
  let F : X → X → ℝ := fun x y => B.indicator 1 (x,y)
  have int : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_const (1:ℝ)).indicator mB
  calc
    _ ≤ μ.real G * a := mul_le_mul_of_nonneg_right enough pa.le
    _ = ∫ x, G.indicator (fun _ => a) x ∂μ := (integral_indicator_const a mG).symm
    _ ≤ ∫ x, ∫ y, F x y ∂μ ∂μ := by
      apply integral_mono ((integrable_const a).indicator mG) int.integral_prod_left
      intro x
      change G.indicator (fun _ => a) x ≤ ∫ y, F x y ∂μ
      by_cases hx : x ∈ G
      · have e : F x = (Z ⁻¹' ball (Z x) R).indicator 1 := by
          funext y
          simp [F,B,hx,Set.indicator,dist_comm (Z x)]
        rw [Set.indicator_of_mem hx,e,integral_indicator_one (mZ measurableSet_ball)]
        have l := lower x hx
        rw [measureReal_def,Measure.map_apply mZ measurableSet_ball] at l
        exact l
      · have e : F x = 0 := by funext y; simp [F,B,hx,Set.indicator]
        simp [e,hx]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap int
    _ ≤ ∫ _, b ∂μ := by
      apply integral_mono int.integral_prod_right (integrable_const _)
      intro y
      change (∫ x, {x | x ∈ G ∧ dist (Z x) (Z y) < R}.indicator 1 x ∂μ) ≤ b
      have known : MeasurableSet {x | x ∈ G ∧ dist (Z x) (Z y) < R} :=
        mG.inter (measurableSet_lt (mZ.dist measurable_const) measurable_const)
      rw [integral_indicator_one known]
      exact upper y
    _ = b := by rw [integral_const,probReal_univ,one_smul]

theorem good_nat (G : ℕ → Set X) (known : ∀ n, MeasurableSet (G n))
    (good : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n) :
    ∀ᶠ n in atTop, 1/2 ≤ μ.real (G n) := by
  have lim := event_limit μ (fun t => G ⌈t⌉₊) (fun _ => known _) (by
    filter_upwards [good] with x hx
    exact tendsto_nat_ceil_atTop.eventually hx)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (lim.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1))] with n hn
  simpa using hn.le

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Real-mesh estimates from exact dimensionality. Positive ball
mass is needed before any logarithm is inverted. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

open Metric
variable {E X : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
variable [SecondCountableTopology E] [MeasurableSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {Z : X → E}
variable {D a b d s v R M : ℝ}

variable {ν : Measure E} [IsProbabilityMeasure ν]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem exact_nonneg (ex : Ball.Exact ν D) : 0 ≤ D := by
  obtain ⟨x,hx⟩ := ex.exists
  refine ge_of_tendsto hx ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with z pz sz
  exact div_nonneg_of_nonpos (Real.log_nonpos measureReal_nonneg measureReal_le_one)
    (Real.log_neg pz sz).le

omit [BorelSpace E] in
theorem large (ex : Ball.Exact ν D) (lt : D < d) (pv : 0 < v) :
    ∀ᵐ y ∂ν, ∀ᶠ n : ℕ in atTop, mesh (n*v*d) ≤ ν.real (ball y (mesh (n*v))) := by
  have h := mesh_limit.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pv)
  have lim : Tendsto (fun n : ℕ => mesh (n*v)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun _ => mesh_pos _⟩
  filter_upwards [ex,Measure.support_mem_ae (μ := ν)] with y hy sy
  filter_upwards [(hy.comp lim).eventually_lt_const lt,h.eventually_lt_const one_pos]
    with n hn small
  have pos : 0 < ν.real (ball y (mesh (n*v))) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp sy _ (ball_mem_nhds y (mesh_pos _))).ne'
      (measure_ne_top _ _)
  rw [unit_cost (mesh_pos _) pos,mesh_bits]
  have step : bits (ν.real (ball y (mesh (n*v)))) ≤ d*bits (mesh (n*v)) := by
    rw [bits,bits,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ log_two_pos.le
    linarith only [(div_lt_iff_of_neg (Real.log_neg (mesh_pos _) small)).mp hn]
  rw [mesh_bits,mul_comm d] at step
  exact step

theorem cost (pv : 0 < v) (ex : Ball.Exact (μ.map Z) D)
    (mZ : Measurable Z) (G : ℕ → Set X) (known : ∀ n, MeasurableSet (G n))
    (typ : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n)
    (upper : ∀ n y, μ.real {x | x ∈ G n ∧ dist (Z x) (Z y) < mesh (n*v)} ≤
      mesh (n*s)*M^n) (lt : D < d) :
    ∀ᶠ n : ℕ in atTop, 1/2 * mesh (n*v*d) ≤ mesh (n*s)*M^n := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) mZ.aemeasurable
  let U := fun n : ℕ => {x | x ∈ G n ∧
    mesh (n*v*d) ≤ (μ.map Z).real (ball (Z x) (mesh (n*v)))}
  have k (n) : MeasurableSet (U n) := (known n).inter
    (measurableSet_le measurable_const ((Ball.measurable_mass _ _).comp mZ))
  have t : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ U n := by
    filter_upwards [typ,ae_of_ae_map mZ.aemeasurable (large ex lt pv)] with x hx hy
    exact hx.and hy
  filter_upwards [good_nat U k t] with n h
  apply intersect_ball mZ (k n) h (mesh_pos _) (fun _ hx => hx.2)
  intro y
  apply le_trans _ (upper n y)
  exact measureReal_mono (fun _ hx => ⟨hx.1.1,hx.2⟩) (measure_ne_top _ _)

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Geometric interface to the prefix variational principle.
Only the compact attractor and the similarities on it are needed.
Each code is evaluated in the span of its own attractor. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

structure System (K : Set E) (g : A → E → E) (r : A → ℝ) (Y : (ℕ → A) → E) : Prop where
  compact : IsCompact K
  live : K.Nonempty
  pos : ∀ i, 0 < r i
  small : ∀ i, r i < 1
  forward : ∀ i, MapsTo (g i) K K
  similar : ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist (g i x) (g i y) = r i * dist x y
  cover : K = range Y
  step : ∀ x : ℕ → A, Y x = g (x 0) (Y (fun n => x (n+1)))

def apply (g : A → E → E) (w : List A) (x : E) := w.foldr g x

def loss (r : A → ℝ) (w : List A) := (w.map (fun i => bits (r i))).sum

structure Trial (A : Type u) where
  I : Type u
  [finite : Fintype I]
  [live : Nonempty I]
  [space : MeasurableSpace I]
  [single : MeasurableSingletonClass I]
  C : Code A I
  q : Law I
  positive : ∀ i, 0 < q i

attribute [instance] Trial.finite Trial.live Trial.space Trial.single

namespace Trial

variable (Q : Trial A)

def chi (r : A → ℝ) := mean Q.q (fun i => loss r (Q.C.spell i))

def projects [MeasurableSpace E] (g : A → E → E) (K : Set E) (D : ℝ) : Prop :=
  ∃ Z : Path Q.I → E, Measurable Z ∧ (∀ x, Z x ∈ K) ∧
    (∀ x, Z x = apply g (Q.C.spell (x 0)) (Z (shift 1 x))) ∧
    Ball.Hausdorff ((iid Q.q).μ.map Z) D

end Trial
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Cost is additive on spellings. Its exponential is exactly the
similarity factor on the compact set. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

namespace System
variable (S : System K g r Y)

theorem loss_append (r : A → ℝ) (u v : List A) :
    loss r (u++v) = loss r u + loss r v := by simp [loss]

theorem loss_block (r : A → ℝ) (C : Code A I) (w : Word I n) :
    loss r (C.pack w) = ∑ i, loss r (C.spell (w i)) := by
  induction n with
  | zero => simp [Code.pack,loss]
  | succ n ih =>
    rw [Code.pack,List.ofFn_succ,List.flatMap_cons,loss_append,Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih _)

omit [NormedAddCommGroup E] in
theorem apply_append (g : A → E → E) (u v : List A) (x : E) :
    apply g (u++v) x = apply g u (apply g v x) := by simp [apply]

theorem mesh_add (s t : ℝ) : mesh (s+t) = mesh s * mesh t := by
  rw [mesh,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  rfl

theorem mesh_cost {z : ℝ} (h : 0 < z) : mesh (bits z) = z := by
  apply le_antisymm
  · rw [unit_cost (mesh_pos _) h,mesh_bits]
  rw [unit_cost h (mesh_pos _),mesh_bits]

include S

theorem inK (x : ℕ → A) : Y x ∈ K := S.cover.symm.subset (mem_range_self _)

theorem maps (v : List A) : MapsTo (apply g v) K K := by
  induction v with
  | nil => exact mapsTo_id _
  | cons i v ih => exact (S.forward i).comp ih

theorem scale (v : List A) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    dist (apply g v x) (apply g v y) = mesh (loss r v)*dist x y := by
  induction v with
  | nil => simp [apply,loss,mesh]
  | cons i v ih =>
    change dist (g i (apply g v x)) (g i (apply g v y)) =
      mesh (bits (r i) + loss r v) * _
    rw [S.similar _ _ (S.maps v hx) _ (S.maps v hy),ih,mesh_add,mesh_cost (S.pos i),mul_assoc]

theorem positive (i : A) : 0 < bits (r i) :=
  div_pos (neg_pos.mpr (Real.log_neg (S.pos i) (S.small i))) log_two_pos

theorem positive_word (v : List A) (pos : 0 < v.length) : 0 < loss r v := by
  induction v with
  | nil => simp at pos
  | cons i v ih =>
    change 0 < bits (r i) + loss r v
    by_cases h : 0 < v.length
    · exact add_pos (S.positive i) (ih h)
    have e : v = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [e,loss] using S.positive i

theorem radius : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R := by
  obtain ⟨R,b⟩ := Metric.isBounded_iff.mp S.compact.isBounded
  exact ⟨max 1 R,one_pos.trans_le (le_max_left _ _),fun x hx y hy =>
    (b hx hy).trans (le_max_right _ _)⟩

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end
