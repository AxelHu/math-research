import CutOverlaps.HistoryRouteFair
import CutOverlaps.HistoryRouteExact
import CutOverlaps.HistoryRouteTriple

/-! A marker stage in a row. The decoder may depend on any public
data, so the separated label is needed only within a public class. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Route
open Cells Dictionary Line Angles
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {l : ℕ} (i : Fin l)

variable {V E X J T : Type} [Finite X] {s : ℕ}

abbrev atSite (Y : Cells q.A) : Cells (Word q.A l) :=
  Y.read (π := fun w : Word q.A l => w i) (measurable_pi_apply i)

abbrev reading (P : Word q.A l → V) : Cells (Word q.A l) :=
  label (fun w => (P w,tail i w))

def stage (P : Word q.A l → V) (Y D : Cells q.A) (budget : ℝ) : Prop :=
  entropy (row q l) univ (atSite q i Y) ((atSite q i D).pair (reading q i P)) ≤ budget

theorem recovered (P : Word q.A l → V) (Y D : Cells q.A)
    (j : q.A → Fin s) (c : q.A → E) (x : q.A → X) (tag : q.A → T)
    (e : E → ℕ → X → X → Prop) (R : E → X → J)
    (pos : 0 < s)
    (fair : Uniform q.ν j (fun a => (c a,x a)))
    (known : ∀ a b, b ∈ D.atPoint a → j b = j a ∧ c b = c a)
    (loop : ∀ t k, k < s → ∀ y, e t k y y)
    (decoder : ∀ t, Endpoints (e t) (R t) s)
    (labelled : ∀ a b, b ∈ D.atPoint a → R (c a) (x a) = R (c a) (x b) → b ∈ Y.atPoint a)
    (edge : ∀ w v, v i ∈ D.atPoint (w i) → P v = P w → tail i v = tail i w →
      tag (v i) = tag (w i) → e (c (w i)) (j (w i)) (x (v i)) (x (w i))) :
    stage q i P Y D (Dictionary.price q.ν x / s + Dictionary.price q.ν tag) := by
  letI := row_prob q l
  let H := (atSite q i D).pair (reading q i P)
  let U := atSite q i (label tag)
  refine (tagged (row q l) (atSite q i Y) H U).trans (add_le_add ?_
    (current_entropy q i (label tag) (blank _)).le)
  rw [le_div_iff₀' (Nat.cast_pos.mpr pos)]
  refine le_trans ?_ (current_entropy q i (label x) (blank _)).le
  refine posterior (e := fun t : E × Tail q.A i => e t.1)
    (R := fun t => R t.1) (row q l) (tail_fair q i fair)
    (fun t => loop t.1) (fun t => decoder t.1) ?_ ?_
  · intro w v hv
    obtain ⟨h,ht⟩ := known (w i) (v i) hv.1.1
    have eq : (P v,tail i v) = (P w,tail i w) := hv.1.2
    obtain ⟨p,r⟩ := Prod.mk.inj eq
    exact ⟨h,Prod.ext ht r,edge w v hv.1.1 p r hv.2⟩
  intro w v hv eq
  exact labelled (w i) (v i) hv.1.1 eq

end CutOverlaps.History.Route
