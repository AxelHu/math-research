import SidonTransfer.Arcs
import SidonTransfer.AffineShell
import SidonTransfer.Separated
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The separation argument works on an arbitrary index type. In particular,
there is no finiteness or positive lower density assumption on the source.
-/

namespace SidonTransfer
open Finset
variable {ι : Type*}

/-- Equality of sums determines the unordered pair, with repetition allowed. -/
def Sidon (x : ι → ℤ) : Prop :=
  ∀ a b c d, x a + x b = x c + x d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

variable {x y : ι → ℤ} {r : ι → ℕ} {w : ℕ → ℝ} {f : ι → ℝ}

/-- If both pairs have already been sorted by shell, then their two
shell labels agree. The real representatives lie in a quarter-circle. -/
theorem align
    (pos : ∀ i, 0 ≤ y i)
    (gap : ∀ i j, r i < r j → 2*y i < y j)
    (rep : ∀ i, 0 ≤ f i ∧ f i ≤ 1/4)
    (circle : ∀ i j k l, y i + y j = y k + y l →
      ∃ a : ℤ, f i + f j - (f k + f l) = a)
    (width : ∀ i j, r i = r j → f i - f j ≤ w (r i))
    (apart : ∀ i j n, r i < r j → r j ≤ n → w n < f j - f i)
    {a b c d : ι} (ab : r a ≤ r b) (cd : r c ≤ r d)
    (h : y a + y b = y c + y d) :
    r a = r c ∧ r b = r d := by
  have bd : r b = r d := by
    rcases lt_trichotomy (r b) (r d) with l|e|g
    · linarith only [pos c, gap b d l, gap a d (ab.trans_lt l), h]
    · exact e
    · linarith only [pos a, gap d b g, gap c b (cd.trans_lt g), h]
  obtain ⟨u,hu⟩ := circle a b c d h
  have small : (-1:ℝ) < u ∧ (u:ℝ) < 1 := by
    constructor <;> linarith only [hu,(rep a).1,(rep a).2,(rep b).1,(rep b).2,
      (rep c).1,(rep c).2,(rep d).1,(rep d).2]
  have u0 : u = 0 := by
    have ints : -1 < u ∧ u < 1 := by exact_mod_cast small
    omega
  rw [u0, Int.cast_zero] at hu
  refine ⟨?_, bd⟩
  rcases lt_trichotomy (r a) (r c) with l|e|g
  · have hw := width b d bd
    rw [bd] at hw
    linarith only [hu,hw,apart a c (r d) l cd]
  · exact e
  · have hw := width d b bd.symm
    rw [← bd] at hw
    linarith only [hu,hw,apart c a (r b) g ab]

/-- A single translation per shell preserves the Sidon property
if the shell identities can be read from sums of two images. -/
theorem translated (hx : Sidon x) (t : ℕ → ℤ)
    (move : ∀ i, y i = x i + t (r i))
    (pos : ∀ i, 0 ≤ y i)
    (gap : ∀ i j, r i < r j → 2*y i < y j)
    (rep : ∀ i, 0 ≤ f i ∧ f i ≤ 1/4)
    (circle : ∀ i j k l, y i + y j = y k + y l →
      ∃ a : ℤ, f i + f j - (f k + f l) = a)
    (width : ∀ i j, r i = r j → f i - f j ≤ w (r i))
    (apart : ∀ i j n, r i < r j → r j ≤ n → w n < f j - f i) :
    Sidon y := by
  have sorted : ∀ a b c d : ι, r a ≤ r b → r c ≤ r d → y a + y b = y c + y d →
      x a + x b = x c + x d := by
    intro a b c d ab cd h
    obtain ⟨ac,bd⟩ := align pos gap rep circle width apart ab cd h
    rw [move a,move b,move c,move d,ac,bd] at h
    linarith
  intro a b c d h
  apply hx
  rcases le_total (r a) (r b) with ab|ba <;> rcases le_total (r c) (r d) with cd|dc
  · exact sorted a b c d ab cd h
  · rw [add_comm (x c)]
    exact sorted a b d c ab dc (by rwa [add_comm (y d)])
  · rw [add_comm (x a)]
    exact sorted b a c d ba cd (by rwa [add_comm (y b)])
  · rw [add_comm (x a),add_comm (x c)]
    exact sorted b a d c ba dc (by rwa [add_comm (y b),add_comm (y d)])

/-- One common translation matches more than k pairs.
The conclusion counts source points, not pairs with multiplicity. -/
theorem translate_many (A U V : Finset ℤ) (k : ℕ)
    (cover : ∀ a ∈ A, ∀ u ∈ U, u-a ∈ V)
    (budget : V.card * k < A.card * U.card) :
    ∃ t ∈ V, k < (A.filter fun a => a+t ∈ U).card := by
  let f : ℤ × ℤ → ℤ := fun z => z.2 - z.1
  have mem : ∀ z ∈ A ×ˢ U, f z ∈ V := by
    rintro ⟨a,u⟩ h
    obtain ⟨ha,hu⟩ := mem_product.mp h
    exact cover _ ha _ hu
  obtain ⟨t,ht,ct⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mem
    (by rwa [card_product] : V.card * k < (A ×ˢ U).card)
  refine ⟨t,ht,ct.trans_le ?_⟩
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨a,u⟩ hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    change u-a = t at he
    have eq : a+t = u := by omega
    exact mem_filter.mpr ⟨(mem_product.mp hp).1, eq.symm ▸ (mem_product.mp hp).2⟩
  · rintro ⟨a,u⟩ hu ⟨b,v⟩ hv hab
    have ea : u-a = t := (mem_filter.mp hu).2
    have eb : v-b = t := (mem_filter.mp hv).2
    change a = b at hab
    exact Prod.ext hab (show u=v by omega)

/-- This does not use a distribution theorem about primes. -/
theorem rounded (hx : Sidon x) {s : ℝ} (hs : 2 ≤ s) :
    Sidon (fun i => ⌊s * x i⌋) := by
  intro a b c d h
  apply hx
  have close : -2 < s * ((x a + x b - (x c + x d) : ℤ) : ℝ) ∧
      s * ((x a + x b - (x c + x d) : ℤ) : ℝ) < 2 := by
    have eq : (⌊s * x a⌋ : ℝ) + ⌊s * x b⌋ = ⌊s * x c⌋ + ⌊s * x d⌋ := by
      exact_mod_cast h
    push_cast
    constructor <;> linarith only [eq,Int.floor_le (s*x a),Int.floor_le (s*x b),
      Int.floor_le (s*x c),Int.floor_le (s*x d),Int.lt_floor_add_one (s*x a),
      Int.lt_floor_add_one (s*x b),Int.lt_floor_add_one (s*x c),Int.lt_floor_add_one (s*x d)]
  generalize heq : x a + x b - (x c + x d) = z at close
  have hz : z = 0 := by
    rcases lt_trichotomy z 0 with l|e|g
    · have b : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      nlinarith [close.1]
    · exact e
    · have b : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith [close.2]
  exact sub_eq_zero.mp (heq.trans hz)


/-- The random marks in the shell-occupancy theorem satisfy the exact hypothesis
used by the paper's unchanged deterministic Sidon argument.  Neither the common
offset nor the choice of real representatives affects this implication. -/
theorem translated_affine (hx : Sidon x) (t : ℕ → ℤ)
    (move : ∀ i, y i = x i + t (r i))
    (pos : ∀ i, 0 ≤ y i) (gap : ∀ i j, r i < r j → 2*y i < y j)
    (z : Affine.Torus) (lift : ∀ i, (f i : Affine.Circle) = Affine.phase (y i) z)
    (rep : ∀ i, 0 ≤ f i ∧ f i ≤ 1/4)
    (width : ∀ i j, r i = r j → f i - f j ≤ w (r i))
    (apart : ∀ i j n, r i < r j → r j ≤ n → w n < f j - f i) :
    Sidon y := by
  apply translated hx t move pos gap rep _ width apart
  intro i j k l h
  have e : ((f i + f j - (f k + f l) : ℝ) : Affine.Circle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_add,lift,lift,lift,lift,
      Affine.equal_sums h z,sub_self]
  obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e
  exact ⟨a,by simpa [zsmul_eq_mul] using ha.symm⟩

end SidonTransfer

namespace SidonTransfer
open Finset

/-- Realise a prescribed running quota by disjoint source pieces, one
translation per shell. The source and target sets may vary arbitrarily and
need not be nested: the explicit cardinality budget suffices. Empty increments
do not need a nonempty set of candidate translations. -/
theorem allocate (A U V : ℕ → Finset ℤ) (K : ℕ → ℕ)
    (h0 : K 0 = 0) (hK : Monotone K)
    (cover : ∀ n, ∀ a ∈ A n, ∀ u ∈ U n, u-a ∈ V n)
    (budget : ∀ n, K n < K (n+1) →
      (V n).card * (K (n+1)-K n-1) < ((A n).card-K n) * (U n).card) :
    ∃ (P : ℕ → Finset ℤ) (t : ℕ → ℤ),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ n, P n ⊆ A n ∧ (P n).card = K (n+1)-K n ∧
        ∀ a ∈ P n, a+t n ∈ U n) ∧
      ∀ n, ∑ i ∈ range n, (P i).card = K n := by
  classical
  let State (n : ℕ) := {T : Finset ℤ // T.card = K n}
  have step (n : ℕ) (T : State n) : ∃ q : Finset ℤ × ℤ,
      Disjoint T.1 q.1 ∧ q.1 ⊆ A n ∧ q.1.card = K (n+1)-K n ∧
        ∀ a ∈ q.1, a+q.2 ∈ U n := by
    by_cases h : K n < K (n+1)
    · let D := A n \ T.1
      have hd : (A n).card-K n ≤ D.card := by
        rw [← T.property]; exact le_card_sdiff _ _
      have hb := lt_of_lt_of_le (budget n h) (Nat.mul_le_mul_right _ hd)
      obtain ⟨t,_,ht⟩ := translate_many D (U n) (V n) (K (n+1)-K n-1)
        (fun a ha => cover n a (mem_sdiff.mp ha).1) hb
      obtain ⟨P,hp,hcard⟩ := exists_subset_card_eq (show K (n+1)-K n ≤
          (D.filter (fun a => a+t ∈ U n)).card by omega)
      have mem {a} (hm : a ∈ P) := mem_filter.mp (hp hm)
      exact ⟨(P,t), Finset.disjoint_left.mpr (fun a ha hp' => (mem_sdiff.mp (mem hp').1).2 ha),
        fun a ha => (mem_sdiff.mp (mem ha).1).1, hcard,fun a ha => (mem ha).2⟩
    · exact ⟨(∅,0),by simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]⟩
  let q (n : ℕ) (T : State n) := Classical.choose (step n T)
  have spec (n : ℕ) (T : State n) := Classical.choose_spec (step n T)
  let advance (n : ℕ) (T : State n) : State (n+1) :=
    ⟨T.1 ∪ (q n T).1,by
      rw [card_union_of_disjoint (spec n T).1,T.property,(spec n T).2.2.1]
      have hmono : K n ≤ K (n+1) := hK (Nat.le_succ n); omega⟩
  let st (n : ℕ) : State n := Nat.rec (motive:=State) ⟨∅,by simp [h0]⟩ advance n
  let P (n : ℕ) := (q n (st n)).1
  let t (n : ℕ) := (q n (st n)).2
  have eqn (n : ℕ) : (st (n+1)).1 = (st n).1 ∪ P n := rfl
  have hist : Monotone (fun n => (st n).1) := monotone_nat_of_le_succ
    (fun n => by change (st n).1 ⊆ (st (n+1)).1; rw [eqn]; exact subset_union_left)
  have past {i j} (h : i < j) : P i ⊆ (st j).1 := by
    apply Finset.Subset.trans (s₂ := (st (i+1)).1) _ (hist h)
    rw [eqn]; exact subset_union_right
  have sep {i j} (h : i < j) : Disjoint (P i) (P j) :=
    Disjoint.mono_left (past h) (spec j (st j)).1
  refine ⟨P,t,fun i j hij => (lt_or_gt_of_ne hij).elim (fun h => sep h) (fun h => (sep h).symm),
    fun n => (spec n (st n)).2,?_⟩
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ,ih,(spec n (st n)).2.2.1]
    have hmono : K n ≤ K (n+1) := hK (Nat.le_succ n); omega

end SidonTransfer

namespace SidonTransfer
/-- One source coordinate has at most one use among all allocated pieces. -/
theorem source_injective {P : ℕ → Finset ℤ}
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) :
    Function.Injective (fun v : {na : ℕ × ℤ // na.2 ∈ P na.1} => v.1.2) := by
  intro a b hab
  change a.1.2 = b.1.2 at hab
  have hij : a.1.1 = b.1.1 := by
    by_contra hne
    exact Finset.disjoint_left.mp (hd hne) a.property (hab.symm ▸ b.property)
  apply Subtype.ext
  exact Prod.ext hij hab

/-- The quota induction and the shell-alignment proof compose for one infinite
indexed Sidon family (not unrelated finite solutions). -/
theorem quota_sidon (X : Set ℤ) (hX : Sidon (fun a : X => a.1))
    (A U V : ℕ → Finset ℤ) (K : ℕ → ℕ) (hA : ∀ n, (A n : Set ℤ) ⊆ X)
    (h0 : K 0 = 0) (hK : Monotone K)
    (cover : ∀ n, ∀ a ∈ A n, ∀ u ∈ U n, u-a ∈ V n)
    (budget : ∀ n, K n < K (n+1) →
      (V n).card * (K (n+1)-K n-1) < ((A n).card-K n) * (U n).card)
    (z : Affine.Torus) (f : ℤ → ℝ) (w : ℕ → ℝ)
    (pos : ∀ j u, u ∈ U j → 0 ≤ u)
    (gap : ∀ i j a b, a ∈ U i → b ∈ U j → i < j → 2*a < b)
    (lift : ∀ j u, u ∈ U j → (f u : Affine.Circle) = Affine.phase u z)
    (rep : ∀ j u, u ∈ U j → 0 ≤ f u ∧ f u ≤ 1/4)
    (width : ∀ j a b, a ∈ U j → b ∈ U j → f a - f b ≤ w j)
    (apart : ∀ i j k a b, a ∈ U i → b ∈ U j → i < j → j ≤ k → w k < f b - f a) :
    ∃ (P : ℕ → Finset ℤ) (t : ℕ → ℤ),
      (∀ n, P n ⊆ A n ∧ ∀ a ∈ P n, a+t n ∈ U n) ∧
      (∀ n, ∑ i ∈ Finset.range n, (P i).card = K n) ∧
      Sidon (fun v : {na : ℕ × ℤ // na.2 ∈ P na.1} => v.1.2 + t v.1.1) := by
  classical
  obtain ⟨P,t,hd,hp,hs⟩ := allocate A U V K h0 hK cover budget
  refine ⟨P,t,fun n => ⟨(hp n).1,(hp n).2.2⟩,hs,?_⟩
  let I := {na : ℕ × ℤ // na.2 ∈ P na.1}
  let Y (v : I) := v.1.2+t v.1.1
  let orig (v : I) : X := ⟨v.1.2,hA _ ((hp _).1 v.property)⟩
  have ix : Function.Injective orig := fun _ _ e => source_injective hd (congrArg Subtype.val e)
  have hx : Sidon (fun v : I => v.1.2) := by
    intro a b c d h
    rcases hX (orig a) (orig b) (orig c) (orig d) h with h'|h'
    · exact Or.inl ⟨ix h'.1,ix h'.2⟩
    · exact Or.inr ⟨ix h'.1,ix h'.2⟩
  have mem (v : I) : Y v ∈ U v.1.1 := (hp v.1.1).2.2 v.1.2 v.property
  exact translated_affine (y:=Y) (r:=fun v : I => v.1.1) (f:=fun v : I => f (Y v))
    hx t (fun _ => rfl) (fun v => pos _ _ (mem v))
    (fun a b h => gap _ _ _ _ (mem a) (mem b) h)
    z (fun v => lift _ _ (mem v)) (fun v => rep _ _ (mem v))
    (fun a b h => width _ _ _ (mem a) (h.symm ▸ mem b))
    (fun a b n h e => apart _ _ _ _ _ (mem a) (mem b) h e)

end SidonTransfer

namespace SidonTransfer
/-- Integer rounding in the running-quota construction, including a tiny
increment straddling one integer. -/
theorem floor_increment {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hi : ⌊p⌋₊ < ⌊p+d⌋₊) :
    ((⌊p+d⌋₊-⌊p⌋₊-1 : ℕ) : ℝ) < d := by
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  linarith [Nat.floor_le (by linarith : 0 ≤ p+d),Nat.lt_floor_add_one p]

/-- The paper's source/target resource estimates imply the exact finite
pigeonhole budget, with its original constants 1/2, 1/4, 3 and 1/32. Here
`W` is the unrounded target weight and `a/Y` the source density. -/
theorem shell_budget {a u v k h : ℕ} {Y W : ℝ}
    (hy : 0 < Y) (hw : 0 ≤ W)
    (hk : 2*k ≤ a) (hv : (v:ℝ) ≤ 3*Y) (hu : W ≤ 4*(u:ℝ))
    (inc : ((h-1 : ℕ):ℝ) < W*(a:ℝ)/(32*Y)) :
    v*(h-1) < (a-k)*u := by
  have hk' : 2*(k:ℝ) ≤ a := by exact_mod_cast hk
  have h1 : (v:ℝ)*((h-1:ℕ):ℝ) ≤ 3*Y*((h-1:ℕ):ℝ) :=
    mul_le_mul_of_nonneg_right hv (by positivity)
  have h2 := (lt_div_iff₀ (by positivity : 0 < 32*Y)).mp inc
  have h3 : W*(a:ℝ) ≤ (4*(u:ℝ))*a := mul_le_mul_of_nonneg_right hu (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (u:ℝ))
  have h5 : (v:ℝ)*((h-1:ℕ):ℝ) < ((a:ℝ)-k)*u := by nlinarith [mul_nonneg hw (by positivity : 0 ≤ (a:ℝ))]
  have hn : ((v*(h-1):ℕ):ℝ) < (((a-k)*u:ℕ):ℝ) := by
    simpa [Nat.cast_sub (show k ≤ a by omega)] using h5
  exact_mod_cast hn

end SidonTransfer
