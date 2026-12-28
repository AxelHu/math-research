module
public import CommutingLifts.CumulantsAligned
public import CommutingLifts.CumulantsCubeRepresentatives

/-!
# The actual vertices and faces of an admissible cube of shifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cube
open Vertex
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

def select : ∀ {n}, Vertex n → Fin n → Bool
  | _, nil => Fin.elim0
  | _, bit b x => Fin.cons b (select x)

theorem select_final (i : Fin n) : select (final n) i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [select,final,ih]

theorem select_initial (i : Fin n) : select (initial n) i = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [select,initial,ih]

theorem Edge.bitwise {i : Fin n} {x y : Vertex n} (h : Edge i x y) :
    select x i = false ∧ select y i = true ∧ ∀ j, j ≠ i → select x j = select y j := by
  induction h with
  | head x =>
    refine ⟨rfl,rfl,?_⟩
    intro j hj
    cases j using Fin.cases with
    | zero => contradiction
    | succ j => simp [select]
  | @later n i x y b h ih =>
    refine ⟨by simp [select,ih.1],by simp [select,ih.2.1],?_⟩
    intro j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [select,Fin.cons_succ]
      exact ih.2.2 j (fun he => hj (congrArg Fin.succ he))

end Cube


namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

/-- An ordered collection of unit changes. The coordinates share the
same coloring at every vertex. Repetitions are allowed if all shifts fit. -/
structure Plan (g : Grid V C T) (s n : ℕ) where
  c : T → Clr s
  pair : Fin n → Pairs T
  b : Vertex n → Pairs T → ℕ
  ok : ∀ x e, b x e ≤ g.minimum e
  change : ∀ {i : Fin n} {x y : Vertex n}, Edge i x y →
    ∀ e, b y e = b x e + if e = pair i then 1 else 0

namespace Plan

def make (D : g.Setting s) (a : Fin n → Pairs T)
    (h : ∀ t, D.b t + ∑ i, (if t = a i then 1 else 0) ≤ g.minimum t) : g.Plan s n where
  c := D.c
  pair := a
  b x t := D.b t + ∑ i, if t = a i ∧ select x i then 1 else 0
  ok x t := by
    apply le_trans _ (h t)
    apply Nat.add_le_add_left
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> grind
  change := by
    intro i x y he t
    rw [add_assoc,add_right_inj]
    have hu : (if t = a i then 1 else 0 : ℕ) =
        ∑ j, if j = i then (if t = a i then 1 else 0 : ℕ) else 0 := by simp
    rw [hu,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hj : j = i
    · subst j
      simp [he.bitwise.1,he.bitwise.2.1]
    · simp [hj,he.bitwise.2.2 j hj]

variable (P : g.Plan s n)

def atV (x : Vertex n) : g.Setting s := ⟨P.c,P.b x,P.ok x⟩

omit [Fintype T] in
theorem rise {i : Fin n} {x y : Vertex n} (e : Edge i x y) :
    Rise (P.atV x) (P.atV y) (P.pair i) := ⟨rfl,P.change e⟩

def tail (P : g.Plan s (n+1)) (b : Bool) : g.Plan s n where
  c := P.c
  pair i := P.pair i.succ
  b x := P.b (bit b x)
  ok x := P.ok (bit b x)
  change h := P.change (.later b h)

def first (P : g.Plan s (n+1)) := P.pair 0

def shrink (P : g.Plan (s+1) (n+1))
    (H : Fusion (P.c P.first.val.1) (P.c P.first.val.2)) : g.Plan s n where
  c := H.q ∘ P.c
  pair := (P.tail true).pair
  b := (P.tail true).b
  ok := (P.tail true).ok
  change := (P.tail true).change

end Plan
end Grid

end Cumulants

end
end CommutingLifts
