module

public import PriceReading.Cuts

/-! Uniform recovery of polynomial words on the relevant sides of every line. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Reading

open Polynomial
variable {F G I : Type*} [Field F] [Finite F] [AddGroup G] [Fintype G] [Fintype I]
  {pos : I → Set Plane} {P : G →+ F[X]} {a : I → F} {d : ℕ}


def ev (a : I → F) (P : G →+ F[X]) (i : I) : G →+ F :=
  (evalRingHom (a i)).toAddMonoidHom.comp P

/-- A single point works simultaneously for every side containing it.
The second conjunct is the vanishing of the added log projection size. -/
def FullReading (pos : I → Set Plane) (a : I → F) (P : G →+ F[X]) : Prop :=
  ∃ z : Plane, ∀ s : Set Plane, Convex ℝ sᶜ → z ∈ s →
    Function.Injective (sideMap pos (ev a P) s) ∧
    info ((sideMap pos (ev a P) s).prod (AddMonoidHom.id G)) =
      info (sideMap pos (ev a P) s)

omit [Finite F] [Fintype G] [Fintype I] in
theorem ev_apply (g : G) (a : I → F) (P : G →+ F[X]) (i : I) :
    ev a P i g = eval (a i) (P g) := rfl

theorem full_of_center {z : Plane} (hc : ∀ w, w ≠ 0 → z ∈ hull pos (active a P) w) :
    FullReading pos a P := by
  refine ⟨z,fun s hs hz => ?_⟩
  have hk : ∀ w, w ≠ 0 → z ∈ wordHull pos (ev a P) w := hc
  exact ⟨recover_word hs hz hk, reading_free _ hs hz hk⟩

theorem chords_recover (ha : Function.Injective a)
    (h : ∀ w, w ≠ 0 → P w ≠ 0 ∧ (P w).natDegree ≤ d)
    (hd : 2*d < Fintype.card I)
    (meet : ∀ i j, ∃ x, x ∈ convexHull ℝ (pos i) ∧ x ∈ convexHull ℝ (pos j)) :
    FullReading pos a P := by
  classical
  let s := Finset.univ.filter fun w : G => w ≠ 0
  have hm : ∀ w, w ∈ s ↔ w ≠ 0 := by simp [s]
  obtain ⟨z,hz⟩ := evaluation_chords (P := P) s ha
    (fun w hw => h w ((hm w).mp hw)) hd meet
  exact full_of_center (z := z) (fun w hw => hz w ((hm w).mpr hw))

theorem arbitrary_recover (ha : Function.Injective a)
    (h : ∀ w, w ≠ 0 → P w ≠ 0 ∧ (P w).natDegree ≤ d)
    (hd : 3*d < Fintype.card I) (hne : ∀ i, (pos i).Nonempty) :
    FullReading pos a P := by
  classical
  let s := Finset.univ.filter fun w : G => w ≠ 0
  have hm : ∀ w, w ∈ s ↔ w ≠ 0 := by simp [s]
  obtain ⟨z,hz⟩ := evaluation_arbitrary (P := P) s ha
    (fun w hw => h w ((hm w).mp hw)) hd hne
  exact full_of_center (z := z) (fun w hw => hz w ((hm w).mpr hw))

end Reading
end PhasePrices
