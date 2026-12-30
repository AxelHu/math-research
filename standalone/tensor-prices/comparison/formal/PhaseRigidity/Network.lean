module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Multiplicative transport on an arbitrary labelled graph

Edges of the transport graph can be reversed by inverting their gain.
We allow loops, repeated vertices, and several gains between the same
vertices. No connectedness assumption or global choice of a spanning
tree enters the consistency test.
-/

namespace PhaseRigidity

/-- A reversible transport law with values in a commutative group. -/
structure Network (V A : Type*) [CommGroup A] where
  edge : V → V → A → Prop
  reverse : ∀ {x y a}, edge x y a → edge y x a⁻¹

namespace Network

variable {V A : Type*} [CommGroup A] (G : Network V A)

/-- A walk of the indicated length and total gain. -/
inductive Walk : V → V → ℕ → A → Prop where
  | nil (x : V) : Walk x x 0 1
  | snoc {x y z : V} {n : ℕ} {a b : A} :
    Walk x y n a → G.edge y z b → Walk x z (n + 1) (a * b)

def Reach (x y : V) : Prop := ∃ n a, G.Walk x y n a

def Consistent : Prop := ∀ ⦃x n a⦄, G.Walk x x n a → a = 1

def Potential (b : V → A) : Prop := ∀ ⦃x y a⦄, G.edge x y a → b y = b x * a

variable {G} {x y z : V} {n m : ℕ} {a b : A}

theorem step (h : G.edge x y a) : G.Walk x y 1 a := by
  simpa using (Walk.nil x).snoc h

theorem Walk.trans (h : G.Walk x y n a) (k : G.Walk y z m b) :
    G.Walk x z (n + m) (a * b) := by
  induction k with
  | nil => simpa using h
  | snoc _ e ih => simpa [Nat.add_assoc, mul_assoc] using ih.snoc e

theorem Walk.reverse (h : G.Walk x y n a) : G.Walk y x n a⁻¹ := by
  induction h with
  | nil => simp [Walk.nil]
  | snoc _ e ih =>
    simpa [Nat.add_comm, mul_inv_rev] using (step (G.reverse e)).trans ih

theorem Walk.reach (h : G.Walk x y n a) : G.Reach x y := ⟨n,a,h⟩

theorem Reach.refl (G : Network V A) (x : V) : G.Reach x x := (Walk.nil x).reach

theorem Reach.symm (h : G.Reach x y) : G.Reach y x := by
  obtain ⟨_,_,h⟩ := h
  exact h.reverse.reach

theorem Reach.trans (h : G.Reach x y) (k : G.Reach y z) : G.Reach x z := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact (h.trans k).reach

theorem Potential.eval {b : V → A} (hb : G.Potential b) (h : G.Walk x y n a) :
    b y = b x * a := by
  induction h with
  | nil => simp
  | snoc _ e ih => rw [hb e,ih,mul_assoc]

theorem Potential.consistent {b : V → A} (hb : G.Potential b) : G.Consistent := by
  intro x n a h
  exact mul_left_cancel ((hb.eval h).symm.trans (mul_one _).symm)

theorem Consistent.unique (hc : G.Consistent) (h : G.Walk x y n a)
    (k : G.Walk x y m b) : a = b := by
  exact mul_inv_eq_one.mp (hc (h.trans k.reverse))

/-- One canonical choice per component, including an isolated vertex. -/
noncomputable def root (G : Network V A) (x : V) : V :=
  (show {y | G.Reach y x}.Nonempty from ⟨x, Reach.refl G x⟩).choose

theorem reach_root (G : Network V A) (x : V) : G.Reach (G.root x) x :=
  (show {y | G.Reach y x}.Nonempty from ⟨x,Reach.refl G x⟩).choose_spec

theorem Reach.root_eq (h : G.Reach x y) : G.root x = G.root y := by
  have he : {z | G.Reach z x} = {z | G.Reach z y} :=
    Set.ext fun _ => ⟨fun h' => Reach.trans h' h, fun h' => Reach.trans h' h.symm⟩
  unfold root
  congr 1
  rw [he]

theorem reach_iff_root_eq : G.Reach x y ↔ G.root x = G.root y := by
  refine ⟨Reach.root_eq,fun he => ?_⟩
  have h := G.reach_root x
  rw [he] at h
  exact h.symm.trans (G.reach_root y)

theorem consistent_iff : G.Consistent ↔ ∃ b, G.Potential b := by
  refine ⟨fun hc => ?_,fun ⟨_,hb⟩ => hb.consistent⟩
  choose n b h using (show ∀ x, ∃ n b, G.Walk (G.root x) x n b from G.reach_root)
  refine ⟨b,fun x y a he => ?_⟩
  have hy := h y
  rw [← (step he).reach.root_eq] at hy
  exact hc.unique hy ((h x).snoc he)

end Network

end PhaseRigidity
