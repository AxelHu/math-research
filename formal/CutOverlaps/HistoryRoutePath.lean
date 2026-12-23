import CutOverlaps.HistoryRouteCapacity

/-! Paths need not carry probabilities. A deterministic endpoint
decoder for a complete walk is already a local disjointness rule. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}
variable {E J : Type*} {s : ℕ}

def Walk (e : ℕ → X → X → Prop) (n : ℕ) (x : ℕ → X) : Prop :=
  ∀ j < n, e j (x j) (x (j+1))

def sources (e : ℕ → X → X → Prop) (n : ℕ) (x : X) : Set X :=
  {z | ∃ u, Walk e n u ∧ u 0 = z ∧ u n = x}

def Endpoints (e : ℕ → X → X → Prop) (R : X → J) (s : ℕ) : Prop :=
  ∀ u v : ℕ → X, Walk e s u → Walk e s v → u 0 = v 0 → u s = v s →
    ∀ j ≤ s, R (u j) = R (v j)

variable {e : ℕ → X → X → Prop} {R : X → J} {n : ℕ} {x y z : X}

theorem initial (e : ℕ → X → X → Prop) (x : X) : sources e 0 x = {x} := by
  ext z
  constructor
  · rintro ⟨u,_,h,h'⟩
    exact h.symm.trans h'
  rintro (rfl : z = x)
  exact ⟨fun _ => z,fun _ h => (Nat.not_lt_zero _ h).elim,rfl,rfl⟩

theorem self (loop : ∀ j < s, ∀ x, e j x x) (hn : n ≤ s) (x : X) :
    x ∈ sources e n x :=
  ⟨fun _ => x,fun i hi => loop i (hi.trans_le hn) x,rfl,rfl⟩

theorem extend (loop : ∀ j < s, ∀ x, e j x x)
    (h : z ∈ sources e n x) (edge : e n x y) (hn : n < s) :
    ∃ u, Walk e s u ∧ u 0 = z ∧ u n = x ∧ u s = y := by
  obtain ⟨u,walk,start,last⟩ := h
  refine ⟨fun j => if j ≤ n then u j else y,?_,by simpa using start,by simpa using last,
    if_neg (not_le.mpr hn)⟩
  intro j hj
  dsimp only
  rcases lt_trichotomy j n with below|rfl|above
  · rw [if_pos below.le,if_pos (Nat.succ_le_of_lt below)]
    exact walk _ below
  · simpa [last] using edge
  rw [if_neg (not_le.mpr above),if_neg (by omega)]
  exact loop _ hj y

theorem advance (loop : ∀ j < s, ∀ x, e j x x)
    (edge : e n x y) (hn : n < s) : sources e n x ⊆ sources e (n+1) y := by
  intro z hz
  obtain ⟨u,w,start,_,last⟩ := extend (s := n+1)
    (fun j hj => loop j (hj.trans_le hn)) hz edge (Nat.lt_succ_self _)
  exact ⟨u,w,start,last⟩

theorem split (loop : ∀ j < s, ∀ x, e j x x) (endpoints : Endpoints e R s)
    (xstep : e n x z) (ystep : e n y z) (hn : n < s)
    (h : (sources e n x ∩ sources e n y).Nonempty) : R x = R y := by
  obtain ⟨_,hx,hy⟩ := h
  obtain ⟨u,wu,su,ux,uz⟩ := extend loop hx xstep hn
  obtain ⟨v,wv,sv,vy,vz⟩ := extend loop hy ystep hn
  rw [←ux,←vy]
  exact endpoints u v wu wv (su.trans sv.symm) (uz.trans vz.symm) n hn.le

end CutOverlaps.History.Route
