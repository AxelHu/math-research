module
public import CommutingLifts.CumulantsTransport

/-!
# Transport on finite slices, retaining short exactness
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Degree Cochains
open scoped Classical

variable {s t n : ℕ} {I J K : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [CommRing K] [IsDomain K] {F : System K s I} {G : System K t J}

namespace Transport
variable {E : Subposet s t} (M : Transport F G E)
    {w : Part s → I → ℕ} {z : Part t → J → ℕ} {d e : ℕ}

/-- Compatibility with a pair of homogeneous projections. It is useful
to allow the two degrees to differ for changes within a single color. -/
def Preserves (w : Part s → I → ℕ) (d : ℕ) (z : Part t → J → ℕ) (e : ℕ) : Prop :=
  ∀ π x i, slice (z π i) e (M.atPart π x i) =
    M.atPart π (fun j => slice (w (E.inc π) j) d (x j)) i

def grade (w : Part s → I → ℕ) (d : ℕ) (z : Part t → J → ℕ) (e n : ℕ) :
    Term w d K n →ₗ[K] Term z e K n :=
  (G.pull z e n).comp ((M.apply n).comp (F.push w d n))

theorem commute (h : M.Preserves w d z e) (v : F.diagram.Vec n) :
    G.push z e n (G.pull z e n (M.apply n v)) =
      M.apply n (F.push w d n (F.pull w d n v)) := by
  rw [G.pushed,F.pushed]
  funext b
  have hid : (E.cell b.1).val.headD ⊤ = E.inc (b.1.val.headD ⊤) := E.head _
  have hh := h (b.1.val.headD ⊤) (fun i => v ⟨E.cell b.1,i⟩) b.2
  rw [← hid] at hh
  exact hh

theorem pushed (h : M.Preserves w d z e) (v : Term w d K n) :
    G.push z e n (M.grade w d z e n v) = M.apply n (F.push w d n v) := by
  rw [grade,LinearMap.comp_apply,LinearMap.comp_apply,M.commute h,F.recover]

theorem pulled (h : M.Preserves w d z e) (v : F.diagram.Vec n) :
    G.pull z e n (M.apply n v) = M.grade w d z e n (F.pull w d n v) := by
  apply G.push_inj _ _ _
  rw [M.pushed h,M.commute h]

def morph (hw : F.Graded w) (hz : G.Graded z) (h : M.Preserves w d z e) :
    Morph (F.finiteComplex w d hw) (G.finiteComplex z e hz) where
  app := M.grade w d z e
  sq n v := by
    change G.diff z e n (M.grade _ _ _ _ n v) =
      M.grade _ _ _ _ (n+1) (F.diff w d n v)
    apply G.push_inj z e _
    rw [← G.lifts z e hz,M.pushed h,M.pushed h,← F.lifts w d hw,M.natural]

theorem grade_inj (h : M.Preserves w d z e) (hinj : Function.Injective (M.apply n)) :
    Function.Injective (M.grade w d z e n) := by
  intro a b h'
  apply F.push_inj w d _
  apply hinj
  rw [← M.pushed h,← M.pushed h,h']

theorem grade_surj (h : M.Preserves w d z e) (honto : Function.Surjective (M.apply n)) :
    Function.Surjective (M.grade w d z e n) := by
  intro v
  obtain ⟨x,hx⟩ := honto (G.push z e n v)
  exact ⟨_,by rw [← M.pulled h x,hx,G.recover]⟩

variable {u : ℕ} {H : Type*} [LinearOrder H] [Fintype H] {B : System K u H}
    {p : Part u → H → ℕ} {a : ℕ} {E' : Subposet t u} (N : Transport G B E')

theorem grade_exact (h : M.Preserves w d z e) (h' : N.Preserves z e p a)
    (hm : Function.Exact (M.apply n) (N.apply n)) :
    Function.Exact (M.grade w d z e n) (N.grade z e p a n) := by
  intro v
  constructor
  · intro hv
    obtain ⟨x,hx⟩ := (hm (G.push z e n v)).mp (by rw [← N.pushed h',hv,map_zero])
    exact ⟨_,by rw [← M.pulled h x,hx,G.recover]⟩
  · rintro ⟨w',rfl⟩
    apply B.push_inj p a _
    rw [map_zero,N.pushed h',M.pushed h]
    exact (hm _).mpr ⟨_,rfl⟩

end Transport
end Restrictions.System

end Cumulants

end
end CommutingLifts
