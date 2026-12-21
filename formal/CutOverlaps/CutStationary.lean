import CutOverlaps.CutPortrait

/-! Shift the deterministic letter cut to time zero. The label is
shifted with the readout, so it is still allowed to inspect the
entire path. No invariance at a random time is needed. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)
variable (j : Fin m)

open StationaryCut
variable (θ : K → Fin 3) (i d : ℕ)

def badgeAtZero (x : Path A) := a.badge s c (a.laws hp) j θ i d
  (a.read hp (shift (-((a.pos j.val+i:ℕ):ℤ)) x))

theorem badge_measurable : Measurable (a.badgeAtZero s c hp j θ i d) :=
  (measurable_of_countable (a.badge s c (a.laws hp) j θ i d)).comp
    ((a.measurable hp).comp (measurable_shift _))

theorem deterministic_view (le : i ≤ a.len j) (k : ℕ) (α δ : ℝ) :
    (∫ x, a.cutLoss s c (a.laws hp) j θ k δ (a.joint hp) α i d x ∂a.joint hp) =
      let L := a.badgeAtZero s c hp j θ i d
      let b := a.pos j.val+i
      let R := a.len j-i
      (∫ w, defects p s c b R L (a.badge_measurable s c hp j θ i d) k α δ w
        ∂law p b R L) := by
  let L := a.badgeAtZero s c hp j θ i d
  let b := a.pos j.val+i
  let R := a.len j-i
  let M := a.badge_measurable s c hp j θ i d
  let Q := law p b R L
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    (recorded b R L M).aemeasurable
  have mp : MeasurePreserving (shift b) p.law p.law := ⟨measurable_shift _,p.stationary _⟩
  let g := record b R L ∘ shift b
  have mq : MeasurePreserving g p.law Q := (preserves p b R L M).comp mp
  have undo (x : Path A) : shift (-(b:ℤ)) (shift b x) = x := by
    funext u
    simp only [shift]
    congr 1
    omega
  have hist (x : Path A) :
      (g x).1 = (block 0 b x,a.badge s c (a.laws hp) j θ i d (a.read hp x)) := by
    change (block 0 b (shift (-(b:ℤ)) (shift b x)),a.badge s c (a.laws hp) j θ i d
      (a.read hp (shift (-(b:ℤ)) (shift b x)))) = _
    rw [undo]
  refine Packet.match_posterior (a.joint hp) (a.suffixPoint s c (a.laws hp) j i)
    k δ Q (observation s c b R) α (a.cutCells s c (a.laws hp) j θ i d) (label Prod.fst)
    (a.source hp) mq ?_ ?_
  · intro x
    exact (a.suffix_path s c hp j le x).trans (observation_eq s c b R L (shift b x)).symm
  intro x y
  change a.read hp y ∈ (rowPrefix (a.laws hp) j i).atPoint (a.read hp x) ∧ _ ↔
    (g y).1 = (g x).1
  rw [hist,hist,Prod.mk.injEq,a.prefix_path hp j le]
  rfl

end CutOverlaps.Dictionary.Layout
