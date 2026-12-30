module

public import PriceReading.Projection
public import PriceReading.Evaluation

/-! Appended homomorphisms on halfplanes, including the whole word. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Reading

variable {G A B I : Type*} [AddGroup G] [AddGroup A] [AddGroup B]
  (pos : I → Set Plane) (read : I → G →+ A)

/-- A symbol is seen by a halfplane if any of its copies lies there. -/
def sideMap (s : Set Plane) : G →+ (I → A) := by
  classical
  exact AddMonoidHom.pi fun i =>
    if (pos i ∩ s).Nonempty then read i else 0

def wordHull (g : G) : Set Plane :=
  hull pos (fun w i => read i w ≠ 0) g

variable {pos read} {s : Set Plane} {z : Plane}

theorem unseen {g : G} (hs : Convex ℝ sᶜ) (hg : sideMap pos read s g = 0) :
    wordHull pos read g ⊆ sᶜ := by
  classical
  apply convexHull_min _ hs
  rintro x ⟨i,hi,hx⟩
  intro hx'
  have hu : (pos i ∩ s).Nonempty := ⟨x,hx,hx'⟩
  have he := congrFun hg i
  simp only [sideMap, AddMonoidHom.pi_apply, ite_eq_left hu, Pi.zero_apply] at he
  exact hi he

section
variable [Finite G] [Finite A] [Finite B] [Finite I]



theorem reading_free (b : G →+ B) (hs : Convex ℝ sᶜ) (hz : z ∈ s)
    (hk : ∀ g, b g ≠ 0 → z ∈ wordHull pos read g) :
    info ((sideMap pos read s).prod b) = info (sideMap pos read s) := by
  rw [projection_equal_iff]
  intro g hg
  by_contra hb
  exact unseen hs hg (hk g hb) hz

end

theorem recover_word (hs : Convex ℝ sᶜ) (hz : z ∈ s)
    (hk : ∀ g, g ≠ 0 → z ∈ wordHull pos read g) :
    Function.Injective (sideMap pos read s) := by
  intro g g' he
  apply sub_eq_zero.mp
  by_contra hn
  have ht : sideMap pos read s (g-g') = 0 := by rw [map_sub,he,sub_self]
  exact unseen hs ht (hk _ hn) hz

end Reading
end PhasePrices
