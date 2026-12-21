import CutOverlaps.ProjectionBudget

/-! The unmarked filtration reveals the actual spelling prefix and
the current shifted row cell. The relative level is counted from
the observed prefix clock. A trial multiplier can be fixed before
revealing the next k levels of this filtration. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)
variable (j : Fin m)


def localTime (h : ℕ) (x : Samples q) := a.tickAt s c q j.val x + h

def openRow (h : ℕ) := (past q j.val).pair (label fun x =>
  a.tag s c q θ j x (a.localTime s c q j h x))

def validTrial (v : RatioMark K) (h : ℕ) (x : Samples q) :=
  a.localTime s c q j h x + k < (a.productAt s c q j.val x * v).level

def testTrial (v : RatioMark K) (h : ℕ) (x : Samples q) :=
  if a.validTrial s c q k j v h x then
    a.bidAgainst s c q θ k δ j v (a.localTime s c q j h x) x else 0

theorem trial_range (hd : 0 ≤ δ) (v : RatioMark K) (h : ℕ) (x : Samples q) :
    0 ≤ a.testTrial s c q θ k δ j v h x ∧ a.testTrial s c q θ k δ j v h x ≤
      capScore K k δ := by
  unfold testTrial
  split
  · exact a.bidAgainst_range s c q θ k δ j v _ x hd
  exact ⟨le_rfl,zero_le_one.trans (score_one k δ hd)⟩

variable {a s c q θ j} {x y : Samples q} {h H : ℕ}

theorem open_prefix (hy : y ∈ (a.openRow s c q θ j h).atPoint x) :
    a.productAt s c q j.val y = a.productAt s c q j.val x :=
  past_product j.isLt.le hy.1

theorem open_field (hy : y ∈ (a.openRow s c q θ j h).atPoint x) :
    (a.frames s c).field q y j = (a.frames s c).field q x j := by
  funext z
  exact congrArg (fun r : RatioMark K => r.act (a.relative s c j z)) (open_prefix hy)

theorem open_time (hy : y ∈ (a.openRow s c q θ j h).atPoint x) (i : ℕ) :
    a.localTime s c q j i y = a.localTime s c q j i x := by
  rw [localTime,localTime,tickAt,tickAt,open_prefix hy]

theorem open_tag (hy : y ∈ (a.openRow s c q θ j h).atPoint x) :
    a.tag s c q θ j y (a.localTime s c q j h x) =
      a.tag s c q θ j x (a.localTime s c q j h x) := by
  conv_lhs => rw [←open_time hy h]
  exact hy.2

theorem open_nested (le : h ≤ H) :
    (a.openRow s c q θ j H).refines (a.openRow s c q θ j h) := by
  intro x y hy
  refine ⟨hy.1,?_⟩
  change a.tag s c q θ j y _ = a.tag s c q θ j x _
  rw [open_time hy h]
  exact Ledger.nested (Reference.grid θ) (Nat.add_le_add_left le _) (open_tag hy)

variable (a s c q θ j)

theorem trial_adapted (v : RatioMark K) :
    History.adapted (a.testTrial s c q θ k δ j v) (a.openRow s c q θ j) (s := k) := by
  intro i z b hb
  have h := open_nested (Nat.le_add_right i k) z hb
  rw [testTrial,testTrial,show a.validTrial s c q k j v i b =
    a.validTrial s c q k j v i z by rw [validTrial,validTrial,open_time hb,open_prefix hb],
    open_time hb]
  split
  · apply a.bidAgainst_same s c q θ k δ j v _ z (open_field h) (open_tag h)
    have fine := open_tag hb
    rw [localTime,←Nat.add_assoc] at fine
    exact fine
  rfl

theorem trial_ok (i : ℕ) (z : Samples q) :
    a.validTrial s c q k j (a.marker s c q j z) i z ↔
      a.current s c q z k (a.localTime s c q j i z) j := by
  rw [validTrial,current,localTime,and_iff_right (Nat.le_add_right _ _)]
  change _ ↔ _ < (a.productAt s c q (j.val+1) z).level
  rw [product_succ]
  exact Iff.rfl

end CutOverlaps.Dictionary.Layout
