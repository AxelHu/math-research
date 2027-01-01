import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! # At most five labels per pair of fresh letters -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace ContactLaw


abbrev Words (I : Type*) (n : ℕ) := (Fin n → I) × (Fin n → I)

variable {I : Type*} [LinearOrder I] {n : ℕ}

def count (x y i : I) : ℤ :=
  (if x = i then 1 else 0) + (if y = i then 1 else 0)

theorem unordered {x y u v : I} (h : ∀ i, count x y i = count u v i) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x = u ∨ x = v := by
    by_contra! hne
    have k := h x
    simp [count,Ne.symm hne.1,Ne.symm hne.2] at k
    split at k <;> omega
  rcases hx with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    by_contra hy
    have k := h y
    simp [count,Ne.symm hy] at k
  · right
    refine ⟨rfl,?_⟩
    by_contra hy
    have k := h y
    simp [count,Ne.symm hy,add_comm] at k

lemma ordered {x y u v : I} (h : ∀ i, count x y i = count u v i)
    (ho : decide (x ≤ y) = decide (u ≤ v)) : x = u ∧ y = v := by
  rcases unordered h with hh|⟨rfl,rfl⟩
  · exact hh
  have he : x = y := by
    rcases le_total x y with hxy|hyx
    · exact le_antisymm hxy (of_decide_eq_true (ho.symm.trans (decide_eq_true hxy)))
    exact le_antisymm (of_decide_eq_true (ho.trans (decide_eq_true hyx))) hyx
  exact ⟨he,he.symm⟩

def mask (i : I) (w : Words I n) (k : Fin n) : Bool × Bool :=
  (decide (w.1 k = i),decide (w.2 k = i))

/-- Use three symbols if the coordinate letter occurs and two order
symbols otherwise. -/
def symbol (i x y : I) : Fin 5 :=
  if x=i then (if y=i then 0 else 1)
  else if y=i then 2 else if x ≤ y then 3 else 4

def encode (i : I) (w : Words I n) (k : Fin n) : Fin 5 :=
  symbol i (w.1 k) (w.2 k)

lemma flag_left (i x y : I) : (symbol i x y).val < 2 ↔ x=i := by
  unfold symbol
  split_ifs <;> simp_all

lemma flag_right (i x y : I) : symbol i x y = 0 ∨ symbol i x y = 2 ↔ y=i := by
  unfold symbol
  split_ifs <;> simp_all

lemma bits {i x y u v : I} (he : symbol i x y = symbol i u v) :
    (decide (x=i),decide (y=i)) = (decide (u=i),decide (v=i)) := by
  have hx : x=i ↔ u=i := by rw [← flag_left i x y,← flag_left i u v,he]
  have hy : y=i ↔ v=i := by rw [← flag_right i x y,← flag_right i u v,he]
  simp only [hx,hy]

lemma symbol_decodes {i x y u v : I} (h : ∀ a, count x y a = count u v a)
    (he : symbol i x y = symbol i u v) : x=u ∧ y=v := by
  rcases unordered h with ht|⟨rfl,rfl⟩
  · exact ht
  have hx : x=i ↔ y=i := by rw [← flag_left i x y,← flag_left i y x,he]
  by_cases hi : x=i
  · exact ⟨hi.trans (hx.mp hi).symm,(hx.mp hi).trans hi.symm⟩
  have hj := mt hx.mpr hi
  simp only [symbol,if_neg hi,if_neg hj] at he
  have hy : decide (x ≤ y) = decide (y ≤ x) := by
    split_ifs at he <;> simp_all
    grind
  exact ordered h hy

/-- Equal revealed bits, and equal letters before the current position,
give the same integer sums of the two fresh basis vectors. -/
def Decodes (i : I) (S : Finset (Words I n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, mask i x = mask i y → ∀ k : Fin n,
    (∀ l < k, x.1 l = y.1 l ∧ x.2 l = y.2 l) →
    ∀ a, count (x.1 k) (x.2 k) a = count (y.1 k) (y.2 k) a

theorem injective_code {i : I} {S : Finset (Words I n)} (hs : Decodes i S) :
    Set.InjOn (encode i) (S : Set (Words I n)) := by
  intro x hx y hy he
  have hm : mask i x = mask i y := funext fun k ↦ bits (congrFun he k)
  have ht (k : Fin n) : x.1 k = y.1 k ∧ x.2 k = y.2 k := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      exact symbol_decodes (hs x hx y hy hm k ih) (congrFun he k)
  exact Prod.ext (funext fun k ↦ (ht k).1) (funext fun k ↦ (ht k).2)

theorem five {i : I} {S : Finset (Words I n)} (hs : Decodes i S) :
    S.card ≤ 5^n := by
  have hi := Finset.card_image_iff.mpr (injective_code hs)
  have ht := Finset.card_le_univ (S.image (encode i))
  rw [hi] at ht
  simpa [Fintype.card_fun,Fintype.card_prod] using ht

theorem weighted {i : I} {S : Finset (Words I n)} (hs : Decodes i S)
    (p : (Fin n → I) → ℝ) (hp : ∀ x, 0 ≤ p x) {B : ℝ}
    (hw : ∀ w ∈ S, p w.1 ≤ B ∧ p w.2 ≤ B) :
    ∑ w ∈ S, p w.1 * p w.2 ≤ 5^n * B^2 := by
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hb := (hp _).trans (hw x hx).1
    calc
      _ ≤ ∑ _w ∈ S, B^2 := Finset.sum_le_sum fun w h' ↦ by
        rw [sq]
        exact mul_le_mul (hw w h').1 (hw w h').2 (hp _) hb
      _ = (S.card : ℝ)*B^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast five hs) (sq_nonneg B)
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
  positivity

end ContactLaw
end
