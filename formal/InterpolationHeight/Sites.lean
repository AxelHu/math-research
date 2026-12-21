import InterpolationHeight.Transfer

/-!
# From the cubic evaluations to the eight-state integer matrix

The identities are polynomial, so the two interpolation matrices can
be checked without division. One three-phase block has denominator
24^3 = 9 * 1536. All coordinates below are in the slot order of (5.1).
-/

namespace InterpolationHeight.Sites

section Evaluations
variable {R : Type*} [CommRing R]

def cubic (a b c d s t : R) : R :=
  a * s^3 + b * s^2 * t + c * s * t^2 + d * t^3

theorem mirror (a b c d s t : R) :
    cubic a b c d t s = cubic d c b a s t := by
  unfold cubic
  ring

/-- Local sites 1, 2, 4, 6 to sites 0, 3, 5, scaled by 24. -/
def rowA (i j k l : R) : R × R × R :=
  (6*i - 8*j + 3*k - l,
   90*i + 120*j - 15*k - 3*l,
   -270*i + 120*j - 27*k - 15*l)

/-- Local sites 0, 1, 4, 6 to sites 2, 3, 5, scaled by 24. -/
def rowC (i j k l : R) : R × R × R :=
  (-72*i + 18*j + 9*k - 3*l,
   -360*i + 180*j + 30*k - 18*l,
   -360*i - 180*j + 18*k - 30*l)

theorem evaluationA (a b c d : R) :
    let L := cubic a b c d
    rowA (L 0 1) (L 1 1) (L 2 1) (L (-2) 1) =
      (24 * L 1 0, 24 * L 1 2, 24 * L 1 (-2)) := by
  dsimp [rowA, cubic]
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext <;> dsimp <;> ring

theorem evaluationC (a b c d : R) :
    let L := cubic a b c d
    rowC (L 1 0) (L 0 1) (L 2 1) (L (-2) 1) =
      (24 * L 1 1, 24 * L 1 2, 24 * L 1 (-2)) := by
  dsimp [rowC, cubic]
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext <;> dsimp <;> ring

end Evaluations

open Transfer

/-- Physical outputs in the three phases are (0,3,5), (1,4,6),
and (2,3,5). Each phase increases the common denominator by 24. -/
def scaledBlock (x : State) : State :=
  let (a₀, a₃, _) := rowA x.x1 x.x2 x.x4 x.x7
  let (b₁, b₄, b₆) := rowA (24 * x.x0) 0 a₃ (24 * x.x6)
  let (c₂, c₃, c₅) := rowC (24 * a₀) b₁ (24^2 * x.x5) b₆
  ⟨24 * b₁, 24^3 * x.x0, c₂, 24 * b₄, 24^3 * x.x3, c₃, 24^3 * x.x7, c₅⟩

def scaleState (a : ℤ) (x : State) : State :=
  ⟨a*x.x0, a*x.x1, a*x.x2, a*x.x3, a*x.x4, a*x.x5, a*x.x6, a*x.x7⟩

theorem transfer_matrix (x : State) : scaledBlock x = scaleState 9 (step x) := by
  simp only [scaledBlock, rowA, rowC, scaleState, step, State.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end InterpolationHeight.Sites
