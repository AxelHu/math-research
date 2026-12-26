import CutOverlaps.ConformalChart
import CutOverlaps.ConformalFreeCode
import CutOverlaps.ConformalStationary
import CutOverlaps.HistorySetsEntropy
import DistinctPressure.PressureRoot

/-! Distinct products act on the actual compact attractor. Their
equalities are the equalities of restrictions in the pressure sums. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit

structure Source (Ω : Set E) (f : A → Lift E) (K : Set E) where
  q : Core Ω f
  o : E
  ho : o ∈ Ω
  eq : K = range (Core.point f o)
  rich : Rich K
  moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p

namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

include r in
theorem inside : K ⊆ r.q.I := r.eq.subset.trans (r.q.range_inside r.ho)

include r in
theorem compact [Finite A] : IsCompact K := by rw [r.eq]; exact r.q.compact_range r.ho

include r in
theorem forward (i : A) : (f i).forward K := by rw [r.eq]; exact r.q.range_forward r.ho i

include r in
theorem back (x : E) (hx : x ∈ K) :
    ∃ i : A, ∃ y ∈ K, evaluate (f i).act y = x := by
  rw [r.eq] at hx ⊢
  exact mem_iUnion.mp (r.q.invariant r.ho ▸ hx)

def onK (w : List A) : Function.End K := fun x => ⟨Transmit.action f w x,Transmit.maps r.forward w x.property⟩

theorem onK_mul (w v : List A) : r.onK (w++v) = r.onK w * r.onK v := by
  funext x
  exact Subtype.ext (Transmit.append r.forward w v x.property)

theorem onK_eq (w v : List A) :
    r.onK w = r.onK v ↔ restrict K f w = restrict K f v := by
  have eq : restrict K f w = restrict K f v ↔
      ∀ x ∈ K, (product f w).act (some x) = (product f v).act (some x) := by
    rw [Lift.restriction_iff _ _ r.rich]
    exact ⟨fun h x hx => congrFun h ⟨x,hx⟩,fun h => funext fun x => h x.property⟩
  rw [eq]
  constructor
  · intro e x hx
    rw [Lift.eval_eq _ (product_forward f r.forward w) hx,
      Lift.eval_eq _ (product_forward f r.forward v) hx]
    exact congrArg (fun a : K => some a.val) (congrFun e ⟨x,hx⟩)
  intro h
  funext x
  exact Subtype.ext (congrArg (fun a : Option E => a.getD 0) (h x x.property))

def products : Submonoid (Function.End K) where
  carrier := range r.onK
  mul_mem' := by
    rintro _ _ ⟨w,rfl⟩ ⟨v,rfl⟩
    exact ⟨w++v,r.onK_mul w v⟩
  one_mem' := ⟨[],by funext x; exact Subtype.ext rfl⟩

def value (w : List A) : r.products := ⟨r.onK w,mem_range_self w⟩

theorem value_mul (w v : List A) : r.value (w++v) = r.value w * r.value v :=
  Subtype.ext (r.onK_mul w v)

theorem value_eq (w v : List A) :
    r.value w = r.value v ↔ restrict K f w = restrict K f v :=
  Subtype.ext_iff.trans (r.onK_eq w v)

theorem value_one : r.value [] = 1 := Subtype.ext (by funext x; exact Subtype.ext rfl)

def spell (a : r.products) := (show ∃ w, r.onK w = a.val from a.property).choose

theorem spelled (a : r.products) : r.value (r.spell a) = a :=
  Subtype.ext (show ∃ w, r.onK w = a.val from a.property).choose_spec

end Source
end CutOverlaps.Lorentz.Distinct
end

/-! Fixed-length levels of the product monoid and the map sets
of the pressure sums are canonically equivalent. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit
namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

def scale (a : r.products) := size K (product f (r.spell a)).act

theorem scale_value [Nontrivial E] (w : List A) :
    r.scale (r.value w) = size K (product f w).act :=
  (product f _).size_eq (product_forward f r.forward _) _ (product_forward f r.forward _)
    r.rich (fun _ hx => congrFun ((r.value_eq _ _).mp (r.spelled _)) ⟨_,hx⟩)

def entry (x : Maps f K n) := r.value (List.ofFn x.property.choose)

theorem entry_injective (n : ℕ) : Function.Injective (r.entry (n := n)) := by
  intro x y eq
  have a : restrict K f (List.ofFn x.property.choose) = x.val := x.property.choose_spec
  have b : restrict K f (List.ofFn y.property.choose) = y.val := y.property.choose_spec
  exact Subtype.ext (a.symm.trans (((r.value_eq _ _).mp eq).trans b))

theorem entry_scale [Nontrivial E] (x : Maps f K n) :
    r.scale (r.entry x) = sizeOn f K x := r.scale_value _

variable [Fintype A]

def alphabet := Finset.univ.image (fun i => r.value [i])

def stage (n : ℕ) := r.alphabet ^ n

theorem mem_stage {a : r.products} :
    a ∈ r.stage n ↔ ∃ w : List A, w.length = n ∧ r.value w = a := by
  induction n generalizing a with
  | zero =>
    rw [stage,pow_zero,Finset.mem_one]
    constructor
    · rintro rfl
      exact ⟨[],rfl,r.value_one⟩
    rintro ⟨w,h,rfl⟩
    rw [List.length_eq_zero_iff.mp h,r.value_one]
  | succ n ih =>
    rw [stage,pow_succ',Finset.mem_mul]
    constructor
    · rintro ⟨_,hx,_,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := ih.mp hy
      exact ⟨i::w,by simp [hw],r.value_mul [i] w⟩
    rintro ⟨(_|⟨i,w⟩),h,rfl⟩
    · simp at h
    exact ⟨r.value [i],Finset.mem_image_of_mem _ (Finset.mem_univ i),
      r.value w,ih.mpr ⟨w,Nat.succ.inj h,rfl⟩,(r.value_mul [i] w).symm⟩

theorem stage_nonempty [Nonempty A] (n : ℕ) : (r.stage n).Nonempty :=
  (Finset.univ_nonempty.image _).pow

theorem stage_image (n : ℕ) : r.stage n = Finset.univ.image (r.entry (n := n)) := by
  ext a
  rw [r.mem_stage,Finset.mem_image]
  constructor
  · rintro ⟨w,rfl,rfl⟩
    let x : Maps f K w.length := ⟨restrict K f w,w.get,by
      change restrict K f (List.ofFn w.get) = _
      rw [List.ofFn_get]⟩
    exact ⟨x,Finset.mem_univ _,(r.value_eq ..).mpr x.property.choose_spec⟩
  rintro ⟨x,_,rfl⟩
  exact ⟨List.ofFn x.property.choose,List.length_ofFn,rfl⟩

theorem stage_add (m n : ℕ) : r.stage (m+n) = r.stage m * r.stage n :=
  pow_add r.alphabet m n

end Source
end CutOverlaps.Lorentz.Distinct
end

/-! A full pair rules out loss of dimension on the smaller coded
attractor. It suffices to compare the real dimensions of two
Lorentz hulls after taking complex spans in one coordinate frame. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Matrix Module PlaceSelect.Flags

theorem rank_total {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (d : V →ₗ[ℝ] Col ι)
    (full : Submodule.span ℂ (range d) = ⊤) :
    Fintype.card ι ≤ finrank ℝ V := by
  let b := Module.finBasis ℝ V
  let U := Submodule.span ℂ (range (d ∘ b))
  have mem (x : V) : d x ∈ U := by
    have hx : x ∈ Submodule.span ℝ (range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨i,rfl⟩ := e
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ a b => rw [map_add]; exact U.add_mem a b
    | smul c y _ a =>
      have eq : c • d y = (c : ℂ) • d y := by funext i; exact Complex.real_smul
      rw [map_smul,eq]
      exact U.smul_mem _ a
  have top : U = ⊤ := by
    rw [eq_top_iff,←full,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact mem x
  have le : finrank ℂ U ≤ Fintype.card (Fin (finrank ℝ V)) :=
    finrank_range_le_card (R := ℂ) (d ∘ b)
  rw [top,finrank_top,Fintype.card_fin] at le
  simpa [Col] using le

variable [FiniteDimensional ℝ E] {L : Set E}

omit [FiniteDimensional ℝ E] in
theorem hull_le (sub : L ⊆ K) : hull L ≤ hull K :=
  Submodule.span_mono (image_mono sub)

theorem full_hull (d : Coordinates K) (h : ∀ i, (f i).forward K)
    (live : L.Nonempty) (sub : L ⊆ K) (inside : ∀ i, (f i).forward L)
    {a b : A} (full : Code.Full (d.letters f h a) (d.letters f h b)) :
    hull L = hull K := by
  obtain ⟨x,hx⟩ := live
  let inc := Submodule.inclusion (hull_le sub)
  let t := d.coord.comp inc
  let u := pointRay (sub hx)
  have nz : d.coord u ≠ 0 := d.pt_ne ⟨x,sub hx⟩
  have top : Submodule.span ℂ (range t) = ⊤ := by
    rw [eq_top_iff,←full.span nz]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    let g (v : Bool) := if v then b else a
    have read_eq : read (Code.pair (d.letters f h a) (d.letters f h b)) w =
        read (d.letters f h) (w.map g) := by
      unfold PlaceSelect.Flags.read
      rw [List.map_map]
      have e : d.letters f h ∘ g = Code.pair (d.letters f h a) (d.letters f h b) := by
        funext i; cases i <;> rfl
      rw [e]
    rw [read_eq,d.read_coord]
    exact ⟨(product f (w.map g)).onHull (product_forward f inside _) (pointRay hx),rfl⟩
  have le := rank_total t top
  change Fintype.card (Fin (finrank ℝ (hull K))) ≤ _ at le
  rw [Fintype.card_fin] at le
  exact Submodule.eq_of_le_of_finrank_eq (hull_le sub)
    (le_antisymm (Submodule.finrank_mono (hull_le sub)) le)

end CutOverlaps.Lorentz.Distinct
end

/-! The variational hypotheses for the actual exact restrictions.
Only the compact-domain distortion bound and a concatenation identity
are needed for uniform control of the geometric charge. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

def token (f : A → Lift E) (K : Set E) (n : ℕ) (w : Word A n) : Maps f K n :=
  ⟨cut K (full f w),w,rfl⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] in
theorem token_onto : Function.Surjective (token f K n) := by
  intro y
  exact ⟨y.property.choose,Subtype.ext y.property.choose_spec⟩

def wordCost (f : A → Lift E) (K : Set E) : Charge A := fun _ w => cost K (full f w)

namespace Distinct.Source
variable (r : Source Ω f K)

omit [Nontrivial E] [Fintype A] [Nonempty A] in
theorem entry_token (w : Word A n) :
    r.entry (token f K n w) = r.value (List.ofFn w) :=
  (r.value_eq _ _).mpr (token f K n w).property.choose_spec

include r in
omit [Nontrivial E] [Fintype A] [Nonempty A] in
theorem token_join (w v : Word A (m+n))
    (e : token f K m (Spectrum.left m n w) = token f K m (Spectrum.left m n v))
    (a : token f K n (Spectrum.right m n w) = token f K n (Spectrum.right m n v)) :
    token f K (m+n) w = token f K (m+n) v := by
  apply r.entry_injective
  rw [r.entry_token,r.entry_token,List.ofFn_add,List.ofFn_add,r.value_mul,r.value_mul]
  have h₁ := congrArg r.entry e
  have h₂ := congrArg r.entry a
  rw [r.entry_token,r.entry_token] at h₁ h₂
  exact congrArg₂ (· * ·) h₁ h₂

def reader : Spectrum.Reading.{u,v} A where
  Out := fun n => ↥(Maps f K n)
  read := token f K
  join := r.token_join

include r in
omit [Nonempty A] [Fintype A] in
theorem token_cost (w : Word A n) :
    bits (sizeOn f K (token f K n w)) = wordCost f K n w :=
  congrArg bits (sizeOn_eq f r.forward r.rich _ w rfl)

include r in
omit [Nonempty A] in
theorem regular : Regular (per (wordCost f K)) := by
  have nn : 0 ≤ -bits r.q.c.distortion := by
    rw [bits,neg_div,neg_neg]
    exact div_nonneg (Real.log_nonneg r.q.c.distortion_ge) log_two_pos.le
  refine Almost.regular ?_ nn
  intro m n x
  have h := r.q.defect r.rich.1 r.compact r.inside r.forward
    (List.ofFn (block 0 m x)) (List.ofFn (block m n x))
  have eq : List.ofFn (block 0 (m+n) x) =
      List.ofFn (block 0 m x) ++ List.ofFn (block m n x) := by
    rw [List.ofFn_add]
    congr 2
    funext i
    simp [block]
  unfold wordCost full
  rw [eq,abs_of_nonneg h.1]
  exact h.2

def model (r : Source Ω f K) (p : Reference A) : Spectrum.Model.{u,v} A where
  d := r.reader
  onto _ := token_onto
  r := p
  scale _ := sizeOn f K
  pos _ := sizeOn_pos f r.forward r.rich r.compact
  regular := by
    have e : loss r.reader (fun _ => sizeOn f K) = per (wordCost f K) := by
      funext n w
      exact congrArg (· / (n:ℝ)) (r.token_cost w)
    rw [e]
    exact r.regular
  lower := by
    have pr : 0 < bits r.q.c.ratio :=
      div_pos (neg_pos.mpr (Real.log_neg r.q.c.ratio_pos r.q.c.ratio_lt)) log_two_pos
    refine ⟨bits r.q.c.ratio / 2,by positivity,?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (-bits r.q.c.constant / (bits r.q.c.ratio / 2)))] with n h
    intro y
    obtain ⟨w,rfl⟩ := token_onto (f := f) (K := K) y
    have b := r.q.log_bounds r.rich.1 r.compact r.inside r.forward (List.ofFn w)
    rw [List.length_ofFn] at b
    rw [r.token_cost]
    exact le_trans (by linarith only [(div_le_iff₀ (half_pos pr)).mp h]) b
  upper := by
    obtain ⟨B,_,h⟩ := r.q.log_upper r.rich.1 r.compact r.inside r.forward
    refine ⟨B,Eventually.of_forall fun n y => ?_⟩
    obtain ⟨w,rfl⟩ := token_onto (f := f) (K := K) y
    have b := h (List.ofFn w)
    rw [List.length_ofFn] at b
    rw [r.token_cost]
    exact b

end Distinct.Source
end CutOverlaps.Lorentz
end

/-! Every positive level contains at least two restricted maps.
Read the simultaneous code at one such level. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit
namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

open PlaceSelect.Flags

include r in
theorem many [Nonempty A] (hn : 0 < n) : Nontrivial (Maps f K n) := by
  let i := Classical.arbitrary A
  obtain ⟨x,hx,fix⟩ := r.q.fixed r.ho i
  have inK : x ∈ K := r.eq.symm.subset hx
  have eq (k : ℕ) : (product f (List.replicate k i)).act (some x) = some x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,product,Lift.act_mul,ih,fix]
  cases n with
  | zero => omega
  | succ k =>
    by_contra no
    have sub := not_nontrivial_iff_subsingleton.mp no
    let w (j : A) := j :: List.replicate k i
    have mem (j : A) : restrict K f (w j) ∈ Maps f K (k+1) := by
      have size : (w j).length = k+1 := by simp [w]
      rw [←size]
      exact ⟨(w j).get,by
        change restrict K f (List.ofFn (w j).get) = _
        rw [List.ofFn_get]⟩
    apply r.moves
    refine ⟨some x,fun j => ?_⟩
    have e : restrict K f (w j) = restrict K f (w i) :=
      congrArg Subtype.val (sub.elim ⟨_,mem j⟩ ⟨_,mem i⟩)
    have ex : (product f (w j)).act (some x) = (product f (w i)).act (some x) :=
      congrFun e ⟨_,in_hull inK⟩
    simp only [w,product,Lift.act_mul,eq,fix] at ex
    exact ex

structure Book (r : Source Ω f K) where
  d : Coordinates K
  s : Prepared d r.forward

theorem book [Finite A] [Nonempty A] : Nonempty (Book r) := by
  obtain ⟨d⟩ := hull_frame r.rich
  obtain ⟨s,_⟩ := free_code r.q r.ho r.eq d r.forward r.rich r.moves
  exact ⟨⟨d,s⟩⟩

end Source

def letter (hn : 0 < n) (x : Maps f K n) : Token f K := ⟨n,x,hn⟩

theorem letter_injective (hn : 0 < n) :
    Function.Injective (letter (f := f) (K := K) hn) := by
  intro x y h
  exact Subtype.ext (congrArg (fun i : Token f K => i.value.val) h)

theorem letter_surjective (hn : 0 < n) {i : Token f K} (hi : i.level = n) :
    ∃ x, letter hn x = i := by
  subst n
  exact ⟨i.value,rfl⟩

namespace Source.Book
open PlaceSelect.Flags
variable [FiniteDimensional ℝ E] {r : Source Ω f K} (b : r.Book)

def word (hn : 0 < n) (x : Maps f K n) := b.s.word (letter hn x)

theorem length (hn : 0 < n) (x : Maps f K n) :
    (b.word hn x).length = n + b.s.extra n := b.s.length _

theorem positive (hn : 0 < n) (x : Maps f K n) : 0 < (b.word hn x).length := b.s.positive _

theorem free (hn : 0 < n) :
    Function.Injective (fun w : List (Maps f K n) => restrict K f (w.flatMap (b.word hn))) := by
  intro x y eq
  apply List.map_injective_iff.2 (letter_injective hn)
  apply b.s.free
  simpa only [List.flatMap_map,word,Function.comp_def] using eq

theorem pair [Nonempty A] (hn : 0 < n) :
    ∃ i j : Maps f K n, Code.Full (read (b.d.letters f r.forward) (b.word hn i))
      (read (b.d.letters f r.forward) (b.word hn j)) := by
  obtain ⟨u,v,hu,hv,_,_,hit⟩ := b.s.pair n hn (r.many hn)
  obtain ⟨i,rfl⟩ := letter_surjective hn hu
  obtain ⟨j,rfl⟩ := letter_surjective hn hv
  exact ⟨i,j,hit⟩

end Source.Book
end CutOverlaps.Lorentz.Distinct
end

/-! Uniform bounds on the derivative supremum attached to a
distinct map. Use the evaluation point of the second factor for
the lower bound after prepending a block. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit
namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

variable [Nontrivial E] [Fintype A]

theorem scale_pos (x : r.products) : 0 < r.scale x :=
  Core.size_positive r.rich.1 r.compact r.forward _

theorem scale_one : r.scale 1 = 1 := by
  obtain ⟨_,_,eq⟩ := Lift.maximum _ (product_forward f r.forward []) r.rich.1 r.compact
  rw [←r.value_one,r.scale_value,eq]
  exact inv_one

theorem scale_mul (x y : r.products) :
    r.scale (x*y) ≤ r.scale x * r.scale y := by
  have t := Core.submultiplicative r.rich.1 r.compact r.forward (r.spell x) (r.spell y)
  rwa [←r.scale_value,←r.scale_value,←r.scale_value,r.value_mul,r.spelled,r.spelled] at t

theorem scale_upper {x : r.products} (hx : x ∈ r.stage n) :
    r.scale x ≤ r.q.c.constant * r.q.c.ratio ^ n := by
  obtain ⟨w,rfl,rfl⟩ := r.mem_stage.mp hx
  rw [r.scale_value]
  exact r.q.size_upper r.rich.1 r.compact r.inside r.forward _

variable [Nonempty A]

theorem scale_lower :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ n, ∀ x ∈ r.stage n, b ^ n ≤ r.scale x := by
  obtain ⟨b,hb,small,low⟩ := r.q.size_lower r.rich.1 r.compact r.inside r.forward
  refine ⟨b,hb,small,?_⟩
  intro n x hx
  obtain ⟨w,rfl,rfl⟩ := r.mem_stage.mp hx
  rw [r.scale_value]
  exact low w

theorem prepend :
    ∃ b : ℝ, 0 < b ∧ ∀ n, ∀ x ∈ r.stage n, ∀ y, b ^ n * r.scale y ≤ r.scale (x*y) := by
  obtain ⟨b,hb,_,low⟩ := r.q.lower
  refine ⟨b,hb,?_⟩
  intro n x hx y
  obtain ⟨w,rfl,rfl⟩ := r.mem_stage.mp hx
  let v := r.spell y
  obtain ⟨z,hz,eq⟩ := Lift.maximum _ (product_forward f r.forward v) r.rich.1 r.compact
  obtain ⟨a,ha,e⟩ := product_forward f r.forward v z hz
  have bound := Lift.le_size _ (product_forward f r.forward (w ++ v)) r.compact hz
  rw [product_append,Lift.scale_mul,e] at bound
  have right : r.scale (r.value w * y) = size K (product f w * product f v).act := by
    have h := r.scale_value (w++v)
    rw [product_append,r.value_mul,show r.value v = y from r.spelled _] at h
    exact h
  rw [right,show r.scale y = (product f v).scale (some z) from eq]
  exact (mul_le_mul_of_nonneg_right (low _ _ (r.inside ha))
    ((product f v).scale_pos _).le).trans bound

end Source
end CutOverlaps.Lorentz.Distinct
end

/-! At each positive level the coded attractor is inside K and
spans exactly the same intrinsic sphere. No auxiliary dimension
or density assumption on the new alphabet is needed. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit PlaceSelect.Flags
namespace Source.Book
variable [FiniteDimensional ℝ E] {r : Source Ω f K} (b : r.Book)

def maps (hn : 0 < n) := blocks f (b.word hn)

def core (hn : 0 < n) : Core Ω (b.maps hn) := blocked r.q (b.word hn) (b.positive hn)

def small (hn : 0 < n) := range (Core.point (b.maps hn) r.o)

theorem subset [Finite A] (hn : 0 < n) : b.small hn ⊆ K :=
  (b.core hn).minimal r.ho r.compact.isClosed r.rich.1 (r.inside.trans r.q.inside)
    (blocks_forward (b.word hn) r.forward)

theorem forward (hn : 0 < n) (x : Maps f K n) : (b.maps hn x).forward (b.small hn) :=
  (b.core hn).range_forward r.ho x

theorem flatten (hn : 0 < n) (w : List (Maps f K n)) :
    product (b.maps hn) w = product f (w.flatMap (b.word hn)) := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [product,List.flatMap_cons,product_append,ih]; rfl

variable [Finite A] [Nonempty A]

theorem moves (hn : 0 < n) :
    ¬ ∃ p : Option E, ∀ i, (b.maps hn i).act p = p := by
  obtain ⟨i,j,hit⟩ := b.pair hn
  have no := duo_moves b.d r.forward r.q r.inside r.compact r.rich
    (b.positive hn i) (b.positive hn j) hit
  rintro ⟨p,hp⟩
  apply no
  refine ⟨p,?_⟩
  rintro (_|_)
  · exact hp i
  exact hp j

theorem equal_hull (hn : 0 < n) : hull (b.small hn) = hull K := by
  letI : Nontrivial (Maps f K n) := r.many hn
  obtain ⟨i,j,hit⟩ := b.pair hn
  apply full_hull b.d (blocks_forward (b.word hn) r.forward)
    (range_nonempty _) (b.subset hn) (b.forward hn) (a := i) (b := j)
  rw [blocks_letters (b.word hn) r.forward b.d]
  exact hit

theorem dimension_eq (hn : 0 < n) : dimension (b.small hn) = dimension K := by
  rw [dimension,b.equal_hull,dimension]

theorem system (hn : 0 < n) : Nonempty (Source Ω (b.maps hn) (b.small hn)) := by
  letI : Nontrivial (Maps f K n) := r.many hn
  exact ⟨⟨b.core hn,r.o,r.ho,rfl,(b.core hn).rich r.ho rfl (b.moves hn),b.moves hn⟩⟩

theorem free_on_small (hn : 0 < n) :
    Function.Injective (fun w => restrict (b.small hn) (b.maps hn) w) := by
  intro w v eq
  have t : EqOn (product (b.maps hn) w).act (product (b.maps hn) v).act
      (sphere (hull (b.small hn))) := fun p hp => congrFun eq ⟨p,hp⟩
  rw [b.equal_hull,b.flatten,b.flatten] at t
  exact b.free hn (funext fun x => t x.property)

end Source.Book
end CutOverlaps.Lorentz.Distinct
end

/-! Subadditivity on distinct intrinsic products, with the same
normalization before and after blocking. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit
namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

open DistinctPressure.Pressure
variable [Nontrivial E] [Fintype A] [Nonempty A]

def Z (s : ℝ) (n : ℕ) := part (r.stage n) r.scale s

def pressure (s : ℝ) :=
  sInf ((fun n : ℕ => DistinctPressure.Pressure.bits (r.Z s n) / n) '' Set.Ici 1)

omit [Nonempty A] in
theorem sum (s : ℝ) (n : ℕ) :
    r.Z s n = ∑ x : Maps f K n, (sizeOn f K x)^s := by
  rw [Z,part,r.stage_image,Finset.sum_image (r.entry_injective n).injOn]
  exact Finset.sum_congr rfl (fun x _ => by rw [r.entry_scale])

theorem Z_pos (s : ℝ) (n : ℕ) : 0 < r.Z s n :=
  part_pos (r.stage_nonempty n) (fun _ _ => r.scale_pos _) s

omit [Nonempty A] in
theorem Z_submult (hs : 0 ≤ s) (m n : ℕ) :
    r.Z s (m+n) ≤ r.Z s m * r.Z s n := by
  unfold Z part
  rw [r.stage_add,Finset.mul_def]
  refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.rpow_nonneg
    ((r.scale_pos _).le) _).trans ?_
  rw [Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  exact (Real.rpow_le_rpow ((r.scale_pos _).le) (r.scale_mul _ _) hs).trans_eq
    (Real.mul_rpow (r.scale_pos a).le (r.scale_pos b).le)

theorem subadditive (hs : 0 ≤ s) : Subadditive (fun n => DistinctPressure.Pressure.bits (r.Z s n)) :=
  fun m n => (bits_le (r.Z_pos s (m+n)) (r.Z_submult hs m n)).trans_eq
    (bits_mul (r.Z_pos s m) (r.Z_pos s n))

theorem bounded (hs : 0 ≤ s) :
    BddBelow (range fun n : ℕ => DistinctPressure.Pressure.bits (r.Z s n) / n) := by
  obtain ⟨b,hr,small,low⟩ := r.scale_lower
  refine ⟨s * DistinctPressure.Pressure.bits b,?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n = 0
  · simp only [hn,Nat.cast_zero,div_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hs ((bits_le hr small.le).trans_eq bits_one)
  obtain ⟨a,ha⟩ := r.stage_nonempty n
  have sum : r.scale a ^ s ≤ r.Z s n :=
    Finset.single_le_sum (f := fun a => r.scale a ^ s)
      (fun _ _ => Real.rpow_nonneg (r.scale_pos _).le _) ha
  have le := bits_le (Real.rpow_pos_of_pos (pow_pos hr n) s)
    ((Real.rpow_le_rpow (pow_pos hr n).le (low n a ha) hs).trans sum)
  rw [bits_rpow (pow_pos hr n),bits_pow] at le
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  exact (show s * DistinctPressure.Pressure.bits b * n =
    s * (n * DistinctPressure.Pressure.bits b) by ring).trans_le le

theorem limit (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits (r.Z s n) / n) atTop (𝓝 (r.pressure s)) :=
  by simpa only [Subadditive.lim,pressure] using (r.subadditive hs).tendsto_lim (r.bounded hs)

theorem level_gain (hs : 0 ≤ s) (hn : 0 < n) : r.pressure s * n ≤ DistinctPressure.Pressure.bits (r.Z s n) :=
  by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp
    simpa only [Subadditive.lim,pressure] using (r.subadditive hs).lim_le_div (r.bounded hs) hn.ne'

end Source
end CutOverlaps.Lorentz.Distinct
end

/-! Entropy at a free level. For every Bernoulli law the cell
of a product is exactly the spelling cylinder. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open Components TestGeometry

open History.Sets

def Free (f : A → Lift E) (K : Set E) :=
  Function.Injective (fun w => restrict K f w)

namespace Free
variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
variable (free : Free f K) (h : ∀ i, (f i).forward K)
variable (ν : Measure A) [IsProbabilityMeasure ν] (pos : ∀ i, 0 < ν.real {i})
include free

theorem cell (n : ℕ) (x : Path A) :
    (productLabel (intrinsic f h) n).atPoint x = cylinder 0 (block 0 n x) := by
  ext y
  rw [product_eq,intrinsic_eq]
  change restrict K f (List.ofFn (block 0 n y)) = restrict K f (List.ofFn (block 0 n x)) ↔
    block 0 n y = block 0 n x
  exact ⟨fun e => List.ofFn_injective (free e),fun e => by rw [e]⟩

include pos

theorem score (n : ℕ) (x : Path A) :
    Cells.score (Line.bernoulli ν).law univ (productLabel (intrinsic f h) n)
      (Cells.trivialCells A) x = ∑ i : Fin n, surprise ν (shift i.val x) := by
  rw [one_score,free.cell]
  change CutOverlaps.bits ((Line.independent ν).real _) = _
  rw [Line.Iid.probability,Line.Iid.weight,CutOverlaps.bits,
    Real.log_prod (fun _ _ => (pos _).ne'),←Finset.sum_neg_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by simp [surprise,CutOverlaps.bits,shift,block]

theorem entropy (n : ℕ) :
    entropyOf (Line.bernoulli ν) (productLabel (intrinsic f h) n) =
      n * ∫ w, surprise ν w ∂(Line.bernoulli ν).law := by
  have integrable (i : Fin n) :
      Integrable (fun x => surprise ν (shift i.val x)) (Line.bernoulli ν).law :=
    (shift_preserving (Line.bernoulli ν) i.val).integrable_comp_of_integrable (paid ν)
  rw [entropyOf,Cells.entropy,Measure.restrict_univ]
  simp_rw [free.score h ν pos]
  rw [integral_finset_sum _ (fun i _ => integrable i)]
  simp only [mean_preserved (shift_preserving (Line.bernoulli ν) _) (paid ν),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem rate :
    rateOf (intrinsic f h) (Line.bernoulli ν) =
      ∫ w, surprise ν w ∂(Line.bernoulli ν).law := by
  apply tendsto_nhds_unique (rate_limit _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [free.entropy h ν pos,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

end Free
end CutOverlaps.Lorentz.Distinct
end

/-! The derivative comparison for every coded letter and every
evaluation point. Both constants are uniform in the level and the
auxiliary law. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit PlaceSelect.Flags
namespace Source.Book
variable [FiniteDimensional ℝ E] {r : Source Ω f K} (b : r.Book)

variable [Nontrivial E] [Fintype A] [Nonempty A]

omit [Fintype A] [Nonempty A] in
theorem center (hn : 0 < n) (i : Maps f K n) :
    size K (product f ((letter hn i).spell b.d r.forward)).act = sizeOn f K i := by
  rw [←r.scale_value,←r.entry_scale]
  apply congrArg r.scale
  apply (r.value_eq _ _).mpr
  exact (b.s.spelling (letter hn i)).trans
    (show restrict K f (List.ofFn i.property.choose) = i.val from i.property.choose_spec).symm

theorem compare :
    ∃ D B : ℝ, 1 ≤ D ∧ 1 ≤ B ∧
    ∀ (n : ℕ) (hn : 0 < n) (i : Maps f K n) (x : E), x ∈ K →
      sizeOn f K i ≤ (D * B ^ (b.s.extra n)) * (b.maps hn i).scale (some x) ∧
      (b.maps hn i).scale (some x) ≤ D * sizeOn f K i := by
  obtain ⟨a,pa,sa,low⟩ := r.q.lower
  let C := r.q.c.constant
  let D := max r.q.c.distortion (C*C)
  have pc : 0 < C := r.q.c.constant_pos
  have sd : 1 ≤ D := r.q.c.distortion_ge.trans (le_max_left _ _)
  have pd := one_pos.trans_le sd
  refine ⟨D,a⁻¹,sd,(one_le_inv₀ pa).mpr sa.le,?_⟩
  intro n hn i x hx
  let t := letter hn i
  let l := b.s.left t
  let w := t.spell b.d r.forward
  let v := b.s.right t
  have len : l.length + v.length = b.s.extra n := by
    have e := b.length hn i
    change (b.s.word t).length = _ at e
    rw [b.s.padded,List.length_append,List.length_append,t.spell_size] at e
    change l.length+n+v.length = _ at e
    omega
  obtain ⟨y,hy,ey⟩ := product_forward f r.forward v x hx
  obtain ⟨z,hz,ez⟩ := product_forward f r.forward w y hy
  have product_eq : (b.maps hn i).scale (some x) =
      (product f l).scale (some z) * (product f w).scale (some y) *
      (product f v).scale (some x) := by
    change (product f (b.s.word t)).scale _ = _
    rw [b.s.padded,product_append,product_append,Lift.scale_mul,ey,Lift.scale_mul,ez]
  have high (p : List A) (a : E) (ha : a ∈ K) : (product f p).scale (some a) ≤ C := by
    exact (r.q.decay p (r.inside ha)).trans
      (mul_le_of_le_one_right pc.le
        (pow_le_one₀ r.q.c.ratio_pos.le r.q.c.ratio_lt.le))
  let L := (product f l).scale (some z)
  let M := (product f w).scale (some y)
  let R := (product f v).scale (some x)
  have pl : 0 < L := Lift.scale_pos _ _
  have pm : 0 < M := Lift.scale_pos _ _
  have pr : 0 < R := Lift.scale_pos _ _
  rw [product_eq,←b.center hn i]
  change size K (product f w).act ≤ D * (a⁻¹)^b.s.extra n * (L*M*R) ∧
    L*M*R ≤ D * size K (product f w).act
  constructor
  · have h : size K (product f w).act ≤ D*M :=
      (r.q.size_compare r.rich.1 r.compact r.inside r.forward w (r.inside hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) pm.le)
    have small : a ^ b.s.extra n ≤ L*R := by
      rw [←len,pow_add]
      exact mul_le_mul (low l _ (r.inside hz)) (low v _ (r.inside hx))
        (pow_nonneg pa.le _) pl.le
    rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg pa.le _)).trans ?_
    exact (mul_le_mul_of_nonneg_left small (mul_nonneg pd.le pm.le)).trans_eq (by ring)
  have h : M ≤ size K (product f w).act :=
    Lift.le_size _ (product_forward f r.forward w) r.compact hy
  have big : L*R ≤ D := (mul_le_mul (high l z hz) (high v x hx) pr.le pc.le).trans
    (le_max_right _ _)
  rw [mul_right_comm]
  exact mul_le_mul big h pm.le pd.le

end Source.Book
end CutOverlaps.Lorentz.Distinct
end
