module

public import PhaseRigidity.Finite
public import Mathlib.Algebra.Group.Even

@[expose] public section

/-!
# Graphs with a prescribed product on every edge

The gain of a pair of consecutive edges with labels a and b is b/a.
Thus ordinary transport on the two-step graph tests all alternating
products on even closed walks. Its components may split a connected
component of the original graph into two parity classes.
-/

namespace PhaseRigidity

structure Graph (V A : Type*) [CommGroup A] where
  edge : V → V → A → Prop
  symm : ∀ {x y a}, edge x y a → edge y x a

namespace Graph

variable {V A : Type*} [CommGroup A] (G : Graph V A)

/-- Two-step transport incorporates all parallel edges and self-loops. -/
def pairs : Network V A where
  edge x z r := ∃ y a b, G.edge x y a ∧ G.edge y z b ∧ r = b / a
  reverse := by
    rintro x z _ ⟨y,a,b,h,k,rfl⟩
    exact ⟨y,b,a,G.symm k,G.symm h,inv_div _ _⟩

/-- Every even closed walk has alternating product one. -/
def Balanced : Prop := G.pairs.Consistent

/-- An odd closed walk is an even walk followed by one edge.
At a common starting vertex its forced root square is a/r. -/
def OddSquare : Prop :=
  ∀ ⦃x y n r a⦄, G.pairs.Walk x y n r → G.edge y x a → IsSquare (a / r)

/-- A simultaneous one-copy solution. -/
def Scalar (s : V → A) : Prop :=
  ∀ ⦃x y a⦄, G.edge x y a → a = s x * s y

/-- A common multiplier on each component, with vertex-dependent scales. -/
def Normal (b ρ : V → A) : Prop :=
  ∀ ⦃x y a⦄, G.edge x y a → a = b x * b y * ρ x ∧ ρ x = ρ y

variable {G} {x y z : V} {a c : A}

theorem two_step (h : G.edge x y a) (k : G.edge y z c) :
    G.pairs.edge x z (c/a) := ⟨y,a,c,h,k,rfl⟩

theorem Scalar.potential {s : V → A} (h : G.Scalar s) : G.pairs.Potential s := by
  rintro x z _ ⟨y,a,c,ha,hc,rfl⟩
  rw [h ha,h hc,← mul_div_assoc,eq_comm,div_eq_iff_eq_mul]
  ac_rfl

theorem Scalar.oddSquare {s : V → A} (h : G.Scalar s) : G.OddSquare := by
  intro x y n r a hw he
  refine ⟨s x,?_⟩
  rw [h he,h.potential.eval hw,div_eq_iff_eq_mul]
  ac_rfl

theorem Normal.potential {b ρ : V → A} (h : G.Normal b ρ) : G.pairs.Potential b := by
  rintro x z _ ⟨y,a,c,ha,hc,rfl⟩
  rw [(h ha).1,(h hc).1,(h ha).2,← mul_div_assoc,eq_comm,div_eq_iff_eq_mul]
  ac_rfl

theorem Normal.odd_value {b ρ : V → A} (h : G.Normal b ρ) {n : ℕ} {r : A}
    (hw : G.pairs.Walk x y n r) (he : G.edge y x a) :
    a / r = b x * b x * ρ x := by
  rw [(h (G.symm he)).1,h.potential.eval hw,div_eq_iff_eq_mul]
  ac_rfl

private theorem common {b : V → A} (h : G.pairs.Potential b)
    (he : G.edge x y a) (hf : G.edge x z c) :
    a / (b x * b y) = c / (b x * b z) := by
  have hh := h (two_step (G.symm he) hf)
  rw [← mul_div_assoc,eq_comm,div_eq_iff_eq_mul] at hh
  rw [div_eq_div_iff_mul_eq_mul]
  calc
    _ = b x * (b z * a) := by ac_rfl
    _ = _ := by rw [← hh]; ac_rfl

theorem balanced_iff_normal : G.Balanced ↔ ∃ b ρ, G.Normal b ρ := by
  classical
  refine ⟨fun h => ?_,fun ⟨_,_,h⟩ => h.potential.consistent⟩
  obtain ⟨b,hb⟩ := Network.consistent_iff.mp h
  have hex (x : V) : ∃ t : A, ∀ y a, G.edge x y a → t = a / (b x * b y) := by
    by_cases hx : ∃ y a, G.edge x y a
    · obtain ⟨y,a,he⟩ := hx
      exact ⟨_,fun _ _ hf => common hb he hf⟩
    exact ⟨1,fun y a he => (hx ⟨y,a,he⟩).elim⟩
  choose ρ hρ using hex
  refine ⟨b,ρ,fun x y a he => ?_⟩
  rw [hρ x y a he,hρ y x a (G.symm he),mul_div_cancel,mul_comm (b y)]
  exact ⟨rfl,rfl⟩

/-- All odd closed walks based at the same vertex prescribe the
same value. Different roots need only give the same square class. -/
theorem Balanced.odd_unique (h : G.Balanced) {n m : ℕ} {r s : A}
    (hw : G.pairs.Walk x y n r) (he : G.edge y x a)
    (hv : G.pairs.Walk x z m s) (hf : G.edge z x c) : a/r = c/s := by
  obtain ⟨_,_,hn⟩ := balanced_iff_normal.mp h
  rw [hn.odd_value hw he,hn.odd_value hv hf]

end Graph

end PhaseRigidity
