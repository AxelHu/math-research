module

public import PriceWeyr.Wiring

/-!
# Exact count for the paired-row probe

The pinned tables are in bijection with two free translations and one
vector in the polynomial kernel. The result is about a concrete family
of permutation counts, independent of tensor price assumptions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Polynomial

universe u
variable {n : ℕ} {V : Type u} [AddCommGroup V] [Module Bit V]
variable {A : Module.End Bit V} {c : ℕ → Bit} {hn : 0 < n} {r : Rows n → V × V}

def seed (hn : 0 < n) (r : Rows n → V × V) : V :=
  (r (baseR hn)).1 - (r none).1

def build (A : Module.End Bit V) (c : ℕ → Bit) (p : V × V) (u : V) : Rows n → V × V
  | none => p
  | some (.inl i) => (p.1 + state A c u i.val, p.2)
  | some (.inr i) =>
    (p.1 + c i.val • u, p.2 + (state A c u i.val - c i.val • u))

@[simp] theorem seed_build (hn : 0 < n) (A : Module.End Bit V) (c : ℕ → Bit)
    (p : V × V) (u : V) : seed hn (build A c p u) = u := by
  simp [seed, baseR, R, build]

private theorem Pinned.row_second (hr : Pinned A hn c r) (k : ℕ) :
    (r (atR n k)).2 = (r none).2 := by
  unfold atR
  split
  · exact hr.second _
  · rfl

/-- Forward propagation, including the final edge back to the base point. -/
theorem Pinned.propagate (hr : Pinned A hn c r) (k : ℕ) (hk : k ≤ n) :
    (r (atR n k)).1 = (r none).1 + state A c (seed hn r) k := by
  induction k with
  | zero =>
    rw [atR,dite_eq_left hn,state_zero]
    simp [seed,baseR]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have hR : (r (R i)).1 = (r none).1 + state A c (seed hn r) k := by
      have he := ih (Nat.le_of_succ_le hk)
      rw [atR,dite_eq_left (show k < n from hk)] at he
      exact he
    have hS : (r (S i)).1 = (r none).1 + c k • seed hn r := hr.first i
    have hT : (r (S i)).2 =
        (r none).2 + (state A c (seed hn r) k - c k • seed hn r) := by
      apply add_left_cancel (a := (r (S i)).1)
      rw [hr.third i, hr.second i, hS, hR]
      abel
    have h4 := hr.fourth i
    rw [hr.row_second, hS, hT, map_add] at h4
    apply add_right_cancel (b := A (r none).2)
    rw [← h4,state_step]
    abel

theorem Pinned.kernel (hr : Pinned A hn c r) : state A c (seed hn r) n = 0 := by
  have h := hr.propagate n le_rfl
  simpa [atR] using h.symm

theorem Pinned.recover (hr : Pinned A hn c r) : build A c (r none) (seed hn r) = r := by
  funext a
  rcases a with (_ | (i | i))
  · rfl
  · have h := hr.propagate i.val i.isLt.le
    rw [atR,dite_eq_left i.isLt] at h
    exact Prod.ext h.symm (hr.second i).symm
  · have h := hr.propagate i.val i.isLt.le
    rw [atR,dite_eq_left i.isLt] at h
    refine Prod.ext (hr.first i).symm ?_
    change (r none).2 + (state A c (seed hn r) i.val - c i.val • seed hn r) = (r (S i)).2
    apply add_left_cancel (a := (r (S i)).1)
    rw [hr.third, hr.second, hr.first, h]
    unfold seed
    abel

theorem build_pinned (hn : 0 < n) (p : V × V) {u : V} (hu : state A c u n = 0) :
    Pinned A hn c (build A c p u) := by
  have hnext (i : Fin n) : build A c p u (atR n (i.val+1)) =
      (p.1 + state A c u (i.val+1),p.2) := by
    unfold atR
    split
    · rfl
    · rename_i hi
      rw [show i.val+1 = n by omega, hu,add_zero]
      rfl
  constructor
  · intro i
    simp [build,baseR,R,S]
  · exact fun _ => rfl
  · intro i
    simp only [build,R,S]
    abel
  · intro i
    rw [hnext]
    simp only [S,build,map_add,state_step]
    abel

def solutions (A : Module.End Bit V) (hn : 0 < n) (c : ℕ → Bit) :
    {r // Pinned A hn c r} ≃ ((V × V) × {u // state A c u n = 0}) where
  toFun r := (r.val none, ⟨seed hn r.val, r.property.kernel⟩)
  invFun p := ⟨build A c p.1 p.2.val, build_pinned hn p.1 p.2.property⟩
  left_inv r := Subtype.ext r.property.recover
  right_inv p := Prod.ext rfl (Subtype.ext (seed_build hn A c p.1 p.2.val))

def count (A : Module.End Bit V) (σ : Wiring n) : ℕ := Nat.card {r // Pass A σ r}

def kerSize (A : Module.End Bit V) (P : Bit[X]) : ℕ :=
  Nat.card {u // aeval A P u = 0}

/-- The permutation tuple depends on P and n alone. There are 2n+1
rows and the count includes both free translations. -/
theorem read (hn : 0 < n) (P : Bit[X]) (hd : P.natDegree ≤ n) (h : P.eval 1 = 1) :
    ∃ σ : Wiring n, ∀ (V : Type u) [AddCommGroup V] [Module Bit V] (A : Module.End Bit V),
      count A σ = Nat.card V ^ 2 * kerSize A P := by
  obtain ⟨c,hc⟩ := encode P hd h
  obtain ⟨σ,hσ⟩ := wire.{u} hn c
  refine ⟨σ,?_⟩
  intro V _ _ A
  have eq : Pass A σ = Pinned A hn c := funext fun r => propext (hσ V A r)
  rw [count,eq,Nat.card_congr (solutions A hn c), Nat.card_prod, Nat.card_prod, sq, ← hc]
  rfl

end PhasePrices.Weyr.Probe
