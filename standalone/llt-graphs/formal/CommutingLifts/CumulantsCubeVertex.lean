module
public import CommutingLifts.CumulantsChainHom
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ordered cube vertices and the size of each homogeneous layer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cube
open scoped Classical

/-- The first bit is the first direction in the chosen edge order. -/
inductive Vertex : ℕ → Type where
  | nil : Vertex 0
  | bit {n : ℕ} (b : Bool) (x : Vertex n) : Vertex (n+1)

open Vertex
variable {n : ℕ}

def weight : ∀ {n : ℕ}, Vertex n → ℕ
  | _, nil => 0
  | _, bit false x => weight x
  | _, bit true x => weight x + 1

def final : (n : ℕ) → Vertex n
  | 0 => nil
  | n+1 => bit true (final n)

def initial : (n : ℕ) → Vertex n
  | 0 => nil
  | n+1 => bit false (initial n)

theorem bound (x : Vertex n) : weight x ≤ n := by
  induction x with
  | nil => exact le_rfl
  | bit b x ih => cases b <;> simp only [weight] <;> omega

/-- A directed edge at coordinate i. -/
inductive Edge : {n : ℕ} → Fin n → Vertex n → Vertex n → Prop where
  | head {n : ℕ} (x : Vertex n) : Edge 0 (bit false x) (bit true x)
  | later {n : ℕ} {i : Fin n} {x y : Vertex n} (b : Bool) (h : Edge i x y) :
      Edge i.succ (bit b x) (bit b y)

theorem Edge.rises {x y : Vertex n} {i : Fin n} (h : Edge i x y) : weight y = weight x + 1 := by
  induction h with
  | head => rfl
  | later b _ ih => cases b <;> simp only [weight,ih]

def split (n : ℕ) : Vertex (n+1) ≃ Bool × Vertex n where
  toFun
    | bit b x => (b,x)
  invFun u := bit u.1 u.2
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance (n : ℕ) : Finite (Vertex n) := by
  induction n with
  | zero =>
    have : Subsingleton (Vertex 0) := ⟨fun x y => by cases x; cases y; rfl⟩
    exact Finite.of_subsingleton
  | succ n ih => exact Finite.of_injective _ (split n).injective

abbrev Layer (n p : ℕ) := {x : Vertex n // weight x = p}

def lower (n p : ℕ) : Layer n p → Layer (n+1) p :=
  fun x => ⟨bit false x.val,x.property⟩

def upper (n p : ℕ) : Layer n p → Layer (n+1) (p+1) :=
  fun x => ⟨bit true x.val,congrArg Nat.succ x.property⟩

theorem lower_inj (n p : ℕ) : Function.Injective (lower n p) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z => (split n z.val).2) h

theorem upper_inj (n p : ℕ) : Function.Injective (upper n p) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z => (split n z.val).2) h

theorem count (n p : ℕ) : Nat.card (Layer n p) = n.choose p := by
  induction n generalizing p with
  | zero =>
    cases p with
    | zero =>
      let : Unique (Layer 0 0) := ⟨⟨⟨nil,rfl⟩⟩,fun ⟨x,_⟩ => by cases x; rfl⟩
      exact Nat.card_unique
    | succ p =>
      have : IsEmpty (Layer 0 (p+1)) := ⟨by rintro ⟨x,hx⟩; have := bound x; omega⟩
      simp [Nat.choose]
  | succ n ih =>
    cases p with
    | zero =>
      have hb : Function.Bijective (lower n 0) := by
        refine ⟨lower_inj _ _,?_⟩
        rintro ⟨x,hx⟩
        cases x with
        | bit b x =>
          cases b
          · exact ⟨⟨x,hx⟩,rfl⟩
          · simp [weight] at hx
      rw [← Nat.card_congr (Equiv.ofBijective _ hb),ih]
      simp
    | succ p =>
      let f := Sum.elim (lower n (p+1)) (upper n p)
      have hb : Function.Bijective f := by
        constructor
        · rintro (x|x) (y|y) h
          · exact congrArg Sum.inl (lower_inj _ _ h)
          · have he : bit false x.val = bit true y.val := congrArg Subtype.val h
            cases he
          · have he : bit true x.val = bit false y.val := congrArg Subtype.val h
            cases he
          · exact congrArg Sum.inr (upper_inj _ _ h)
        · rintro ⟨x,hx⟩
          cases x with
          | bit b x =>
            cases b
            · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
            · exact ⟨Sum.inr ⟨x,Nat.succ.inj hx⟩,rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ hb),Nat.card_sum,ih,ih,
        Nat.choose_succ_succ,add_comm]

end Cube

end Cumulants

end
end CommutingLifts
