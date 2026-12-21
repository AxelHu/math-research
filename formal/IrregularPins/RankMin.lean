import IrregularPins.RankWindow

/-! The ranks are actual minima. Plane candidates need not form a finite set. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {Ω V : Type*} [Fintype Ω] {d : ℕ}

def miss (Q : Law Ω) (E : Ω → Prop) := Q.mass (fun x => ¬ E x)

theorem miss_mono (Q : Law Ω) {E G : Ω → Prop}
    (h : ∀ x, 0 < Q.w x → E x → G x) : miss Q G ≤ miss Q E := by
  rw [miss,miss,←Law.ev_indicator,←Law.ev_indicator]
  apply Q.ev_mono
  intro x hx
  by_cases he : E x
  · simp [h x hx he, he]
  · rw [mark,mark,if_pos he]
    exact mark_le_one _

def Least (D : V → ℕ) (test : V → Prop) (e : ∃ v, test v) : V :=
  Classical.choose (Nat.find_spec (show ∃ n, ∃ v, test v ∧ D v = n from
    e.elim fun v h => ⟨D v,v,h,rfl⟩))

theorem least_spec (D : V → ℕ) (test : V → Prop) (e : ∃ v, test v) :
    test (Least D test e) ∧ ∀ v, test v → D (Least D test e) ≤ D v := by
  have f : ∃ n, ∃ v, test v ∧ D v = n := e.elim fun v h => ⟨D v,v,h,rfl⟩
  have hh := Classical.choose_spec (Nat.find_spec f)
  exact ⟨hh.1,fun v h => hh.2.le.trans (Nat.find_min' f ⟨v,h,rfl⟩)⟩

/-- i is the zero-based choice of block length. The final comparison can
use a dummy test accepting only the ambient plane. -/
structure Tubes (Ω V : Type*) (d : ℕ) where
  dim : V → ℕ
  cap : ∀ v, dim v ≤ d
  all : V
  step : ℕ → ℕ
  β : ℕ → ℝ
  pos : ∀ i, 0 < β i
  dec : ∀ i, β (i+1) ≤ β i
  wide : ℕ → ℕ → V → Ω → Prop
  thin : ℕ → ℕ → V → Ω → Prop
  top : ∀ i j x, thin i j all x
  sub : ∀ i j v x, thin i j v x → wide i j v x
  finer : ∀ i j v x, wide (i+1) j v x → thin i j v x
  child : ∀ i j v x, thin i j v x → wide i (step i+j) v x

namespace Tubes

variable (A : Tubes Ω V d) (Q : Law Ω) (i j : ℕ)

theorem avail : ∃ v, miss Q (A.thin i j v) < A.β (i+1) := by
  use A.all
  simpa [miss,Law.mass,A.top] using A.pos (i+1)

theorem avail' : ∃ v, miss Q (A.wide i j v) < A.β i := by
  obtain ⟨v,hv⟩ := A.avail Q i j
  exact ⟨v,(miss_mono Q (fun x _ => A.sub i j v x)).trans_lt (hv.trans_le (A.dec i))⟩

def plane : V := Least A.dim _ (A.avail Q i j)
def high : ℕ := A.dim (A.plane Q i j)
def low : ℕ := A.dim (Least A.dim _ (A.avail' Q i j))

theorem witness : miss Q (A.thin i j (A.plane Q i j)) < A.β (i+1) :=
  (least_spec A.dim _ (A.avail Q i j)).1

theorem bound {v : V} (h : miss Q (A.wide i j v) < A.β i) : A.low Q i j ≤ A.dim v :=
  (least_spec A.dim _ (A.avail' Q i j)).2 v h

theorem interlace : A.low Q i j ≤ A.high Q i j ∧ A.high Q i j ≤ A.low Q (i+1) j := by
  refine ⟨A.bound Q _ _ ((miss_mono Q (fun x _ => A.sub i j _ x)).trans_lt
    ((A.witness Q i j).trans_le (A.dec i))),?_⟩
  exact (least_spec A.dim _ (A.avail Q i j)).2 _
    ((miss_mono Q (fun x _ => A.finer i j _ x)).trans_lt
      (least_spec A.dim _ (A.avail' Q (i+1) j)).1)

end Tubes

end IrregularPins.Persist
