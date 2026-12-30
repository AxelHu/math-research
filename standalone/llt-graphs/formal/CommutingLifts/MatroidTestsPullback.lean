module
public import CommutingLifts.MatroidTestsSupport

/-!
# The flat comparison as a chain map on the specialized modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains Matrix

namespace Flats

variable {s d : ℕ} {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    {P Q : Type*} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q] [OrderTop Q]
    (S : Slice K s d) (A : System K s I)
    (F : Flats s d P) (G : Flats s d Q)

variable {n : ℕ}

theorem head_project (l : List P) :
    (l.map (F.project G)).headD ⊤ = F.project G (l.headD ⊤) := by
  cases l with
  | nil => exact (F.project_top G).symm
  | cons => rfl

theorem pull_exists (x : (G.diagram S A).Vec n) :
    ∃ y : (F.diagram S A).Vec n, ∀ l, Good n l →
      (F.diagram S A).read y l = (G.diagram S A).read x (l.map (F.project G)) := by
  apply (F.diagram S A).pack
  intro l _
  obtain ⟨u,hu⟩ := (G.diagram S A).range x (l.map (F.project G))
  rw [F.head_project G] at hu
  rw [← hu]
  change I → Pol K d at u
  have he := F.grows G (l.headD ⊤)
  let b : I → Pol K d := S.matrix A _ _ he *ᵥ u
  refine ⟨b, ?_⟩
  change S.matrix A (F.label (l.headD ⊤)) ⊥ bot_le *ᵥ (S.matrix A _ _ he *ᵥ u) =
    S.matrix A (G.label (F.project G (l.headD ⊤))) ⊥ bot_le *ᵥ u
  rw [mulVec_mulVec, S.comp]

def pull (n : ℕ) : (G.diagram S A).Vec n →ₗ[Pol K d] (F.diagram S A).Vec n where
  toFun x := (F.pull_exists S A G x).choose
  map_add' x y := by
    apply (F.diagram S A).ext
    intro l hl
    rw [(F.pull_exists S A G (x+y)).choose_spec _ hl,
      (F.diagram S A).read_add, (F.pull_exists S A G x).choose_spec _ hl,
      (F.pull_exists S A G y).choose_spec _ hl, (G.diagram S A).read_add]
  map_smul' a x := by
    apply (F.diagram S A).ext
    intro l hl
    rw [(F.pull_exists S A G (a • x)).choose_spec _ hl,
      (F.diagram S A).read_smul, (F.pull_exists S A G x).choose_spec _ hl,
      (G.diagram S A).read_smul]
    rfl

theorem pull_good (x : (G.diagram S A).Vec n) (l : List P) (h : Good n l) :
    (F.diagram S A).read (F.pull S A G n x) l =
      (G.diagram S A).read x (l.map (F.project G)) :=
  (F.pull_exists S A G x).choose_spec l h

theorem pull_weak (h : F.Stronger G) (x : (G.diagram S A).Vec n) (l : List P)
    (hl : l.Pairwise (· ≤ ·)) :
    (F.diagram S A).read (F.pull S A G n x) l =
      (G.diagram S A).read x (l.map (F.project G)) := by
  by_cases hg : Good n l
  · exact F.pull_good S A G _ _ hg
  rw [Diagram.read, dite_eq_right hg, eq_comm]
  by_contra he
  obtain ⟨hlen,hs,ht⟩ := (G.diagram S A).support _ _ he
  rw [List.length_map] at hlen
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp ht
  have htop := (F.proper G h a).mp heq
  refine hg ⟨hlen,?_,htop ▸ ha⟩
  rw [List.pairwise_map] at hs
  exact (hl.and hs).imp fun t => lt_of_le_of_ne t.1 fun e =>
    t.2.ne (congrArg (F.project G) e)

theorem delta_project {M : Type*} [AddCommGroup M] (g : List Q → M) (l : List P) :
    delta (fun t => g (t.map (F.project G))) l = delta g (l.map (F.project G)) := by
  induction l generalizing g with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, delta, delta]
    exact congrArg (fun v => g (l.map (F.project G)) - v)
      (ih (fun u => g (F.project G b :: u)))

def comparison (h : F.Stronger G) :
    Comparison (G.diagram S A).complex (F.diagram S A).complex where
  f := F.pull S A G
  chain i x := by
    apply (F.diagram S A).ext
    intro l hl
    rw [F.pull_good S A G _ _ hl]
    change (G.diagram S A).read ((G.diagram S A).boundary i x) _ =
      (F.diagram S A).read ((F.diagram S A).boundary i _) _
    have hm := List.pairwise_map.mpr (hl.weak.imp fun t => F.monotone_project G t)
    rw [(G.diagram S A).boundary_weak _ _ hm, ← F.delta_project,
      (F.diagram S A).boundary_good _ _ hl]
    exact delta_eq _ _ fun t ht => (F.pull_weak S A G h _ _ (hl.weak.sublist ht.sub)).symm

end Flats

end MatroidTests

end
end CommutingLifts
