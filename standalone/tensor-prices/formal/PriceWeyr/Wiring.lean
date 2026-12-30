module

public import PriceWeyr.Horner
public import PriceWeyr.Permutation

/-!
# Wiring the polynomial probe with 2n+1 rows

Rows are the base point and two copies of Fin n. Each of the four
columns has a pair of readers. The first reader always uses the identity
permutation, so the output rows must equal the input rows, and only
the four other permutations remain.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

universe u
variable {n : ℕ}

abbrev Rows (n : ℕ) := Option (Fin n ⊕ Fin n)

theorem order (n : ℕ) : Nat.card (Rows n) = 2 * n + 1 := by
  rw [Nat.card_eq_fintype_card]
  simp [Rows, two_mul]

def R (i : Fin n) : Rows n := some (Sum.inl i)
def S (i : Fin n) : Rows n := some (Sum.inr i)
def baseR (hn : 0 < n) : Rows n := R ⟨0,hn⟩
def atR (n k : ℕ) : Rows n := if hk : k < n then R ⟨k,hk⟩ else none

structure Wiring (n : ℕ) where
  first : Equiv.Perm (Rows n)
  second : Equiv.Perm (Rows n)
  third : Equiv.Perm (Rows n)
  fourth : Equiv.Perm (Rows n)

variable {V : Type u} [AddCommGroup V] [Module Bit V]

/-- Equality against the four permutation tests. -/
def Pass (A : Module.End Bit V) (σ : Wiring n) (r : Rows n → V × V) : Prop :=
  (∀ a, (r (σ.first a)).1 = (r a).1) ∧
  (∀ a, (r (σ.second a)).2 = (r a).2) ∧
  (∀ a, (r (σ.third a)).1 + (r (σ.third a)).2 = (r a).1 + (r a).2) ∧
  (∀ a, (r (σ.fourth a)).1 + A (r (σ.fourth a)).2 = (r a).1 + A (r a).2)

/-- The row equations after removing the unnecessary equalities. -/
structure Pinned (A : Module.End Bit V) (hn : 0 < n) (c : ℕ → Bit)
    (r : Rows n → V × V) : Prop where
  first (i : Fin n) :
    (r (S i)).1 = (r none).1 + c i.val • ((r (baseR hn)).1 - (r none).1)
  second (i : Fin n) : (r (R i)).2 = (r none).2
  third (i : Fin n) : (r (S i)).1 + (r (S i)).2 = (r (R i)).1 + (r (R i)).2
  fourth (i : Fin n) :
    (r (S i)).1 + A (r (S i)).2 =
      (r (atR n (i.val+1))).1 + A (r (atR n (i.val+1))).2

private def fromS (f : Fin n → Rows n) : Rows n → Rows n
  | some (.inr i) => f i
  | a => a

private def fromR : Rows n → Rows n
  | some (.inl _) => none
  | a => a

private theorem invS {Z : Type*} (f : Fin n → Rows n) (g : Rows n → Z) :
    (∀ a, g (fromS f a) = g a) ↔ (∀ i, g (S i) = g (f i)) := by
  constructor
  · exact fun h i => (h (S i)).symm
  · rintro h (_ | (i | i))
    · rfl
    · rfl
    · exact (h i).symm

private theorem invR {Z : Type*} (g : Rows n → Z) :
    (∀ a, g (fromR a) = g a) ↔ (∀ i, g (R i) = g none) := by
  constructor
  · exact fun h i => (h (R i)).symm
  · rintro h (_ | (i | i))
    · rfl
    · exact (h i).symm
    · rfl

private theorem pinS (f : Fin n → Rows n) (hf : ∀ i, fromS f (f i) = f i) :
    ∃ σ : Equiv.Perm (Rows n), ∀ (Z : Type u) (g : Rows n → Z),
      (∀ a, g (σ a) = g a) ↔ ∀ i, g (S i) = g (f i) := by
  obtain ⟨σ,hσ⟩ := pin.{u} (fromS f) (by
    rintro (_ | (i | i))
    · rfl
    · rfl
    · exact hf i)
  exact ⟨σ,fun Z g => (hσ _ g).trans (invS f g)⟩

/-- The permutations depend only on the wire bits and length. One
choice works simultaneously for all tested operators. -/
theorem wire (hn : 0 < n) (c : ℕ → Bit) :
    ∃ σ : Wiring n, ∀ (V : Type u) [AddCommGroup V] [Module Bit V]
      (A : Module.End Bit V) (r : Rows n → V × V), Pass A σ r ↔ Pinned A hn c r := by
  let f (i : Fin n) := if c i.val = 0 then (none : Rows n) else baseR hn
  obtain ⟨σ,hσ⟩ := pinS.{u} f (by intro i; unfold f; split <;> rfl)
  obtain ⟨τ,hτ⟩ := pin.{u} (fromR (n := n)) (by rintro (_ | (i | i)) <;> rfl)
  obtain ⟨π,hπ⟩ := pinS.{u} (R (n := n)) (fun _ => rfl)
  obtain ⟨ρ,hρ⟩ := pinS.{u} (fun i : Fin n => atR n (i.val+1))
    (by intro i; unfold atR; split <;> rfl)
  refine ⟨⟨σ,τ,π,ρ⟩, ?_⟩
  intro V _ _ A r
  have hfirst (i : Fin n) :
      (r (f i)).1 = (r none).1 + c i.val • ((r (baseR hn)).1 - (r none).1) := by
    rcases bit_cases (c i.val) with hz|ho
    · simp [f,hz]
    · simp [f,ho]
  unfold Pass
  dsimp only
  rw [hσ V (fun i => (r i).1), hτ V (fun i => (r i).2), invR (fun i => (r i).2),
    hπ V (fun i => (r i).1 + (r i).2), hρ V (fun i => (r i).1 + A (r i).2)]
  simp only [hfirst]
  exact ⟨fun ⟨a,b,d,e⟩ => ⟨a,b,d,e⟩, fun h => ⟨h.first,h.second,h.third,h.fourth⟩⟩

end PhasePrices.Weyr.Probe
