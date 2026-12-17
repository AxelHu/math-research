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
