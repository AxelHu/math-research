import KleinGame.Rules

/-!
# Exact phase check on the support

A marked basis vector has even opposite-coordinate sums, and these
sums coincide. The last two labels are determined by the common sum
and the first two labels. All finite checks use kernel reduction.
-/

namespace KleinGame

def code (k : Fin 2) (a b : Q) : Basis :=
  ![a, b, 2 * Fin.ofNat 4 k.val - a, 2 * Fin.ofNat 4 k.val - b]

theorem code_marked : ∀ (k : Fin 2) (a b : Q), marked (code k a b) = true := by
  decide

theorem decode (u : Basis) (hu : marked u = true) : ∃ k, code k (u 0) (u 1) = u := by
  have ht : ∀ a b c d : Q, marked ![a,b,c,d] = true →
      ∃ k, code k a b = ![a,b,c,d] := by
    decide
  exact (ht (u 0) (u 1) (u 2) (u 3) (by rwa [entries])).imp fun _ h => h.trans (entries u)

private def index (x : Row) (u : Basis) :=
  exponent 0 (ask x 0) (u 0) + exponent 1 (ask x 1) (u 1) +
    exponent 2 (ask x 2) (u 2) + exponent 3 (ask x 3) (u 3)

set_option maxHeartbeats 1600000 in
private theorem check : ∀ (p : Bool) (g : Q) (k : Fin 2) (a b : Q),
    let u := code k a b
    let x := (p,g)
    marked (turn x u) = true ∧
      index x u + square u = signIndex x + square (turn x u) := by
  decide +kernel

theorem reflected (x : Row) (u : Basis) (h : marked u = true) :
    marked (turn x u) = true ∧
      power x u + square u = signIndex x + square (turn x u) := by
  obtain ⟨k, hk⟩ := decode u h
  have hc := check x.1 x.2 k (u 0) (u 1)
  dsimp only at hc
  rw [hk] at hc
  rw [power, Fin.sum_univ_four]
  exact hc

theorem invariant (x : Row) (u : Basis) : marked (turn x u) = true ↔ marked u = true := by
  constructor
  · intro h
    have he := (reflected x (turn x u) h).1
    rwa [turn_twice] at he
  exact fun h => (reflected x u h).1

end KleinGame
