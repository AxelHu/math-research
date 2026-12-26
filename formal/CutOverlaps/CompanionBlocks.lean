import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ProductMeasure
import MobiusOverlaps.Splice

/-! A fresh first sample followed by an independent stream has the original product law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {X : Type*} [MeasurableSpace X]

def cons (z : X × (ℕ → X)) : ℕ → X
  | 0 => z.1
  | i+1 => z.2 i

theorem measurable_cons : Measurable (cons (X := X)) := by
  refine measurable_pi_lambda _ fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

abbrev deckLaw (μ : Measure X) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : ℕ => μ)

theorem deckLaw_cons (μ : Measure X) [IsProbabilityMeasure μ] :
    (μ.prod (deckLaw μ)).map cons = deckLaw μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  let u := s.preimage Nat.succ Nat.succ_injective.injOn
  let a := if 0 ∈ s then t 0 else univ
  let b := Set.pi (↑u) (fun i => t (i+1))
  have ha : ∀ x, x ∈ a ↔ (0 ∈ s → x ∈ t 0) := by
    intro x
    by_cases h : 0 ∈ s <;> simp [a,h]
  have eq : cons ⁻¹' Set.pi (↑s) t = a ×ˢ b := by
    ext z
    change (∀ i ∈ s, cons z i ∈ t i) ↔ z.1 ∈ a ∧ ∀ i ∈ u, z.2 i ∈ t (i+1)
    rw [ha]
    constructor
    · exact fun h => ⟨h 0,fun i hi => h (i+1) ((Finset.mem_preimage (f := Nat.succ)).mp hi)⟩
    rintro ⟨h,l⟩ (_|i) hi
    · exact h hi
    exact l i (Finset.mem_preimage.mpr hi)
  have hb : deckLaw μ b = ∏ i ∈ u, μ (t (i+1)) :=
    Measure.infinitePi_pi _ fun i _ => ht (i+1)
  rw [Measure.map_apply measurable_cons (.pi s.countable_toSet (fun i _ => ht i)),
    eq, Measure.prod_prod,hb]
  have rep : u.map e = s.erase 0 := by
    ext i
    cases i <;> simp [u,e,Finset.mem_preimage]
  have prod : ∏ i ∈ u, μ (t (i+1)) = ∏ i ∈ s.erase 0, μ (t i) := by
    rw [←rep,Finset.prod_map]
    rfl
  rw [prod]
  by_cases h : 0 ∈ s
  · rw [show a = t 0 from if_pos h,← Finset.mul_prod_erase _ _ h]
  · simp [a,h]
end CutOverlaps.Renewal
end

/-! One side of the cut. The pending string is followed by independent marker and string pairs. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}

abbrev Ray (A B : Type*) := ℕ → A ⊕ B
abbrev Deck (A B : Type*) := ℕ → B × List A

def push : List A → Ray A B → Ray A B
  | [], z => z
  | a :: u, z => cons (.inl a, push u z)

def mark (b : B) (z : Ray A B) : Ray A B := cons (.inr b,z)

def readDeck (z : Deck A B) (u : List A) : ℕ → A ⊕ B
  | 0 => match u with
    | [] => .inr (z 0).1
    | a :: _ => .inl a
  | n+1 => match u with
    | [] => readDeck (fun i => z (i+1)) (z 0).2 n
    | _ :: v => readDeck z v n

def deck (z : Deck A B) : Ray A B := readDeck z []

theorem pending (z : Deck A B) (u : List A) : readDeck z u = push u (deck z) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext i
    cases i with
    | zero => rfl
    | succ j => exact congrFun ih j

theorem deck_step (b : B) (u : List A) (z : Deck A B) :
    deck (cons ((b,u),z)) = mark b (push u (deck z)) := by
  funext i
  cases i with
  | zero => rfl
  | succ j => exact congrFun (pending z u) j

variable [MeasurableSpace A] [MeasurableSpace B]

theorem push_measurable (u : List A) : Measurable (push (B := B) u) := by
  induction u with
  | nil => exact measurable_id
  | cons a u ih => exact measurable_cons.comp (measurable_const.prodMk ih)

theorem mark_measurable (b : B) : Measurable (mark (A := A) b) :=
  measurable_cons.comp (measurable_const.prodMk measurable_id)

variable [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)] [Countable A]

omit [MeasurableSpace A] [MeasurableSingletonClass (List A)] [Countable A] in
theorem deck_drop : Measurable (fun z : Deck A B => fun i => z (i+1)) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)

theorem deck_measurable : Measurable (deck (A := A) (B := B)) := by
  suffices h : ∀ n, Measurable (fun p : Deck A B × List A => readDeck p.1 p.2 n) from
    measurable_pi_lambda _ fun i => (h i).comp (measurable_id.prodMk measurable_const)
  intro n
  induction n with
  | zero =>
    apply measurable_from_prod_countable_left
    rintro (_|⟨a,u⟩)
    · exact measurable_inr.comp (measurable_fst.comp (measurable_pi_apply 0))
    exact measurable_const
  | succ n ih =>
    apply measurable_from_prod_countable_left
    rintro (_|⟨a,u⟩)
    · exact ih.comp (deck_drop.prodMk (measurable_snd.comp (measurable_pi_apply 0)))
    exact ih.comp (measurable_id.prodMk (measurable_const (a := u)))
end CutOverlaps.Renewal
end

/-! Countable mixtures, products, and images under a common map. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}

variable {I J X Y : Type*} [Countable I] [Countable J] [MeasurableSpace X] [MeasurableSpace Y]

def mix (a : I → ℝ≥0∞) (p : I → Measure X) : Measure X :=
  Measure.sum fun i => a i • p i

theorem mix_apply (a : I → ℝ≥0∞) (p : I → Measure X) (E : Set X) :
    mix a p E = ∑' i, a i * p i E := by
  simp only [mix,Measure.sum_apply_of_countable,Measure.smul_apply,smul_eq_mul]

theorem mix_prob {a : I → ℝ≥0∞} (h : ∑' i, a i = 1) (p : I → Measure X)
    [∀ i, IsProbabilityMeasure (p i)] : IsProbabilityMeasure (mix a p) := by
  exact ⟨by simp [mix_apply,h]⟩

omit [Countable I] in
theorem mix_map (a : I → ℝ≥0∞) (p : I → Measure X) {f : X → Y} (hf : Measurable f) :
    (mix a p).map f = mix a (fun i => (p i).map f) := by
  simp only [mix, Measure.map_sum hf.aemeasurable,Measure.map_smul]

omit [Countable I] in
theorem mix_left (a : I → ℝ≥0∞) (p : I → Measure X) (q : Measure Y) [SFinite q] :
    (mix a p).prod q = mix a (fun i => (p i).prod q) := by
  simp only [mix,Measure.prod_sum_left,Measure.prod_smul_left]

theorem mix_right (a : I → ℝ≥0∞) (p : I → Measure Y) [∀ i, SFinite (p i)] (q : Measure X) :
    q.prod (mix a p) = mix a (fun i => q.prod (p i)) := by
  simp only [mix,Measure.prod_sum_right,Measure.prod_smul_right]

omit [Countable I] in
theorem mix_prod (a : I → ℝ≥0∞) (p : I → Measure X) (b : J → ℝ≥0∞)
    (q : J → Measure Y) [∀ j, SFinite (q j)] :
    (mix a p).prod (mix b q) =
      mix (fun i : I × J => a i.1 * b i.2) (fun i => (p i.1).prod (q i.2)) := by
  simp only [mix,Measure.prod_sum,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,mul_comm]

theorem mix_zero (a : I → ℝ≥0∞) (ha : ∀ i, a i ≠ 0) (p : I → Measure X) (E : Set X) :
    mix a p E = 0 ↔ ∀ i, p i E = 0 := by
  simp [mix_apply,ENNReal.tsum_eq_zero,mul_eq_zero,ha]
end CutOverlaps.Renewal
end

/-! A renewal law with independent marker types and a full-support string law of finite mean. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}

structure Model (A B : Type*) where
  w : List A → ℝ
  m : ℝ
  weight : ∀ t, 0 < w t
  positive : 0 < m
  one : HasSum w 1
  size : HasSum (fun t => ((t.length:ℝ)+1)*w t) m
  label : B → ℝ≥0∞
  full : ∀ b, label b ≠ 0
  total : ∑' b, label b = 1

namespace Model
variable (p : Model A B)

def mass (t : List A) := ENNReal.ofReal (p.w t)

theorem mass_total : ∑' t, p.mass t = 1 := by
  unfold mass
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => (p.weight t).le) p.one.summable,
    p.one.tsum_eq,ENNReal.ofReal_one]

def draw (i : B × List A) := p.label i.1 * p.mass i.2

theorem draw_total : ∑' i, p.draw i = 1 := by
  rw [ENNReal.tsum_prod']
  simp only [draw,ENNReal.tsum_mul_left,p.mass_total,mul_one,p.total]

def factor := ENNReal.ofReal (1/p.m)
def part (t : List A) := p.factor * p.mass t
def split (i : List A × List A) := p.part (i.1 ++ i.2)

theorem part_ne (t : List A) : p.part t ≠ 0 :=
  mul_ne_zero (ENNReal.ofReal_pos.mpr (one_div_pos.mpr p.positive)).ne'
    (ENNReal.ofReal_pos.mpr (p.weight t)).ne'

theorem split_ne (i : List A × List A) : p.split i ≠ 0 := p.part_ne _

theorem part_real (t : List A) : (p.part t).toReal = p.w t / p.m := by
  rw [part,factor,mass,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_pos.mpr p.positive).le, ENNReal.toReal_ofReal (p.weight t).le]
  ring

theorem normalized : ∑' t, ((t.length:ℝ≥0∞)+1) * p.part t = 1 := by
  have h := p.size.mul_left (1/p.m)
  have nn (t : List A) : 0 ≤ 1/p.m * (((t.length:ℝ)+1)*p.w t) := by
    have := p.weight t
    have := p.positive
    positivity
  have eq := ENNReal.ofReal_tsum_of_nonneg nn h.summable
  rw [h.tsum_eq,one_div,inv_mul_cancel₀ p.positive.ne',ENNReal.ofReal_one] at eq
  have pos := p.positive
  refine Eq.trans ?_ eq.symm
  refine tsum_congr fun t => ?_
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ p.m⁻¹),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (t.length:ℝ)+1),
    ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_natCast,
    ENNReal.ofReal_one,part,factor,one_div,mass]
  ring

end Model
end CutOverlaps.Renewal
end

/-! Cut positions, including both ends of each word, give the length bias exactly. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}

def cutAt (z : (t : List A) × Fin (t.length + 1)) : List A × List A :=
  (z.1.take z.2.val, z.1.drop z.2.val)

def rejoin (z : List A × List A) : (t : List A) × Fin (t.length + 1) :=
  ⟨z.1 ++ z.2,⟨z.1.length, by simp⟩⟩

theorem index_heq {m n : ℕ} {i : Fin m} {j : Fin n} (e : m = n) (h : i.val = j.val) :
    HEq i j := by
  subst n
  exact heq_of_eq (Fin.ext h)

def cuts : ((t : List A) × Fin (t.length + 1)) ≃ List A × List A where
  toFun := cutAt
  invFun := rejoin
  left_inv := by
    rintro ⟨t,i⟩
    have h := Nat.le_of_lt_succ i.isLt
    apply Sigma.ext
    · exact List.take_append_drop i.val t
    apply index_heq
    · simp [rejoin,cutAt]
    simpa only [rejoin,cutAt,List.length_take] using Nat.min_eq_left h
  right_inv := by
    rintro ⟨u,v⟩
    simp [cutAt,rejoin]

theorem sum_splits (f : List A × List A → ℝ≥0∞) :
    ∑' z, f z = ∑' t : List A, ∑ i : Fin (t.length+1), f (t.take i.val,t.drop i.val) := by
  rw [← cuts.tsum_eq f, ENNReal.tsum_sigma']
  exact tsum_congr fun t => tsum_fintype _

theorem Model.split_total (p : Model A B) : ∑' i, p.split i = 1 := by
  rw [sum_splits]
  refine Eq.trans ?_ p.normalized
  refine tsum_congr fun t => ?_
  simp [Model.split,nsmul_eq_mul]
end CutOverlaps.Renewal
end

/-! The exterior begins at a marker. Peeling the first block leaves an independent copy. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]

def outerStep (g : List A → List A) (i : B × List A) : Ray A B → Ray A B :=
  mark i.1 ∘ push (g i.2)

omit [Countable A] [Countable B] in
theorem outerStep_measurable (g : List A → List A) (i : B × List A) :
    Measurable (outerStep g i) := (mark_measurable i.1).comp (push_measurable _)

def Repeats (p : Model A B) (g : List A → List A) (μ : Measure (Ray A B)) : Prop :=
  μ = mix p.draw (fun i => μ.map (outerStep g i))

theorem outer_exists (p : Model A B) (g : List A → List A) :
    ∃ μ : Measure (Ray A B), IsProbabilityMeasure μ ∧ Repeats p g μ := by
  letI : MeasurableSpace (List A) := ⊤
  letI : MeasurableSingletonClass (List A) := ⟨by simp⟩
  let orient : B × List A → B × List A := fun i => (i.1,g i.2)
  let Q := mix p.draw (fun i => Measure.dirac (orient i))
  letI : IsProbabilityMeasure Q := mix_prob p.draw_total _
  let ν := deckLaw Q
  let R := ν.map deck
  have md := deck_measurable (A:=A) (B:=B)
  refine ⟨R,Measure.isProbabilityMeasure_map md.aemeasurable,?_⟩
  have eq : ν = mix p.draw (fun i => ν.map (cons ∘ Prod.mk (orient i))) := by
    refine (deckLaw_cons Q).symm.trans ?_
    change ((mix p.draw (fun i => Measure.dirac (orient i))).prod ν).map cons = _
    rw [mix_left,mix_map _ _ measurable_cons]
    simp only [Measure.dirac_prod,Measure.map_map measurable_cons measurable_prodMk_left]
  unfold Repeats
  calc
    R = (mix p.draw (fun i => ν.map (cons ∘ Prod.mk (orient i)))).map deck :=
      congrArg (Measure.map deck) eq
    _ = _ := by
      rw [mix_map _ _ md]
      congr 1
      funext i
      change (ν.map _).map deck = (ν.map deck).map _
      rw [Measure.map_map md (measurable_cons.comp measurable_prodMk_left),
        Measure.map_map (outerStep_measurable g i) md]
      exact congrArg (fun f => ν.map f) (funext fun z => deck_step _ _ z)
end CutOverlaps.Renewal
end

/-! Reading the two rays in opposite directions gives the path at a chosen cut. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

variable {A B : Type*}
variable [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]

abbrev Pair (A B : Type*) := Ray A B × Ray A B

def atCut (i : List A × List A) (z : Pair A B) : Path (A ⊕ B) :=
  fun k => if k < 0 then push i.1.reverse z.1 (-k-1).toNat else push i.2 z.2 k.toNat

omit [Countable A] [Countable B] in
theorem atCut_measurable (i : List A × List A) : Measurable (atCut (B := B) i) := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases h : k < 0
  · simp only [atCut,h,if_true]
    exact (measurable_pi_apply _).comp ((push_measurable _).comp measurable_fst)
  simp only [atCut,h,if_false]
  exact (measurable_pi_apply _).comp ((push_measurable _).comp measurable_snd)

omit [Countable A] [Countable B] [MeasurableSpace A] [MeasurableSpace B]

theorem move_bit (u v : List A) (a : A) (z : Pair A B) :
    shift 1 (atCut (u,a :: v) z) = atCut (u ++ [a],v) z := by
  funext i
  by_cases left : i < -1
  · simp only [shift,atCut,if_pos (show i+1 < 0 by omega),if_pos (show i < 0 by omega),
      List.reverse_append,List.reverse_singleton,List.singleton_append,
      show (-i-1).toNat = (-(i+1)-1).toNat+1 by omega]
    rfl
  by_cases mid : i = -1
  · subst i
    simp [shift,atCut,push,cons]
  simp only [shift,atCut,if_neg (show ¬ i+1 < 0 by omega),if_neg (show ¬ i < 0 by omega),
    show (i+1).toNat = i.toNat+1 by omega]
  rfl

theorem move_marker (u v : List A) (b : B) (z : Pair A B) :
    shift 1 (atCut (u,[]) (z.1,outerStep id (b,v) z.2)) =
      atCut ([],v) (outerStep List.reverse (b,u) z.1,z.2) := by
  funext i
  by_cases left : i < -1
  · simp only [shift,atCut,if_pos (show i+1 < 0 by omega),if_pos (show i < 0 by omega),
      show (-i-1).toNat = (-(i+1)-1).toNat+1 by omega]
    rfl
  by_cases mid : i = -1
  · subst i
    simp [shift,atCut,push,cons,outerStep,mark]
  simp only [shift,atCut,if_neg (show ¬ i+1 < 0 by omega),if_neg (show ¬ i < 0 by omega),
    show (i+1).toNat = i.toNat+1 by omega]
  rfl
end CutOverlaps.Renewal
end
