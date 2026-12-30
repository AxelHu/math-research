module

public import PriceLine.Digits

/-!
# Two complete descriptions of a word by local labels

The code is a group C with a separating family of coordinate maps.
The prefix map retains the first k coordinates, filling the rest with
identities. Applying the same construction in reverse order gives the
second set of digits, read from the same original letters.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset Function

variable {C : Type*} [Group C] {n : ℕ} {A : Fin n → Type*} [∀ i, Group (A i)]
variable (l : ∀ i, C →* A i)

def Separates : Prop := ∀ x y, (∀ i, l i x = l i y) → x = y

def backward (i : Fin n) : C →* A i.rev := l i.rev

theorem Separates.backward {l : ∀ i, C →* A i} (h : Separates l) :
    Separates (Line.backward l) := by
  intro x y he
  apply h x y
  intro i
  have hh : l i.rev.rev x = l i.rev.rev y := he i.rev
  rw [Fin.rev_rev] at hh
  exact hh

def front (k : ℕ) : C →* ∀ i, A i :=
  MonoidHom.pi fun i => if i.val < k then l i else 1

theorem front_eq (k : ℕ) (x y : C) :
    front l k x = front l k y ↔ ∀ i : Fin n, i.val < k → l i x = l i y := by
  constructor
  · intro h i hi
    simpa only [front,MonoidHom.pi_apply,ite_eq_left hi] using congrFun h i
  intro h
  funext i
  by_cases hi : i.val < k
  · simpa only [front,MonoidHom.pi_apply,ite_eq_left hi] using h i hi
  simp only [front,MonoidHom.pi_apply,ite_eq_right hi,MonoidHom.one_apply]

theorem front_step (i : Fin n) (x y : C) :
    front l (i.val+1) x = front l (i.val+1) y ↔
      front l i.val x = front l i.val y ∧ l i x = l i y := by
  rw [front_eq,front_eq]
  constructor
  · exact fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),h i (Nat.lt_succ_self _)⟩
  intro h j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with he | he
  · exact (Fin.ext he).symm ▸ h.2
  exact h.1 j he

def letters (i : Fin n) := alphabet (front l i.val) (l i)

/-- A local label function, evaluated without access to any earlier site. -/
def label (i : Fin n) : A i → letters l i := offset (letters l i)

def encode (x : C) : ∀ i, letters l i := fun i => label l i (l i x)

theorem front_zero : Nat.card (front l 0).range = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,inferInstance⟩
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  exact Subtype.ext ((front_eq l 0 x y).mpr fun _ h => (Nat.not_lt_zero _ h).elim)

theorem front_card_step (i : Fin n) :
    Nat.card (front l (i.val+1)).range =
      Nat.card (front l i.val).range * Nat.card (letters l i) :=
  range_step _ _ _ (front_step l i)

theorem front_card_prod {k : ℕ} (hk : k ≤ n) :
    Nat.card (front l k).range =
      ∏ i : Fin n, if i.val < k then Nat.card (letters l i) else 1 := by
  induction k with
  | zero => rw [front_zero]; simp
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have he (j : Fin n) :
        (if j.val < k+1 then Nat.card (letters l j) else 1) =
        (if j.val < k then Nat.card (letters l j) else 1) *
          (if j = i then Nat.card (letters l j) else 1) := by
      by_cases hj : j = i
      · subst j
        simp [i]
      have hn : j.val ≠ k := fun h => hj (Fin.ext h)
      have hi : j.val < k+1 ↔ j.val < k := by omega
      simp [hi,hj]
    change Nat.card (front l (i.val+1)).range = _
    rw [front_card_step,show i.val = k from rfl,ih (Nat.le_of_succ_le hk)]
    simp only [he,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

theorem decode_front {x y : C} {k : ℕ} (hk : k ≤ n)
    (h : ∀ i : Fin n, i.val < k → encode l x i = encode l y i) :
    front l k x = front l k y := by
  induction k with
  | zero => exact (front_eq l _ _ _).mpr fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have hp := ih (Nat.le_of_succ_le hk) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    exact (front_step l i _ _).mpr ⟨hp,letter_eq hp (h i (Nat.lt_succ_self _))⟩

variable {l}

theorem Separates.full_card (h : Separates l) :
    Nat.card (front l n).range = Nat.card C :=
  Nat.card_range_of_injective (f := front l n)
    (fun x y he => h x y fun i => (front_eq l n x y).mp he i i.isLt)

theorem Separates.encode_injective (h : Separates l) : Injective (encode l) := by
  intro x y he
  have hf := decode_front l (le_refl n) (fun i _ => congrFun he i)
  exact h x y (fun i => (front_eq l n x y).mp hf i i.isLt)

theorem Separates.encode_bijective [∀ i, Finite (A i)] (h : Separates l) : Bijective (encode l) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨h.encode_injective,?_⟩
  rw [Nat.card_pi,← h.full_card,front_card_prod l (le_refl n)]
  simp only [Fin.is_lt,ite_true]

end PhasePrices.Line
