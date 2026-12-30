module
public import CommutingLifts.PrismArcsOrigin

/-!
# The open path algebra, centrality at every index and the parity-dependent step
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

universe u

variable {S : Type u} [CommRing S] (a b : S)

/-- A coefficient ring with the fixed parameters on the first rung. -/
structure Frame {S : Type u} [CommRing S] (a b : S) where
  R : Type u
  [ring : CommRing R]
  [alg : Algebra S R]
  board : Board R
  left : board.A = algebraMap S R a
  right : board.B = algebraMap S R b

attribute [instance] Frame.ring Frame.alg

namespace Frame

variable {a b} (F : Frame a b)

def advance : Frame a b where
  R := F.board.Step
  board := F.board.up
  left := by rw [Board.up_A,F.left,Board.ground]
  right := by rw [Board.up_B,F.right,Board.ground]

end Frame

def path : ℕ → Frame a b
  | 0 => { R := S, board := origin a b, left := rfl, right := rfl }
  | n+1 => (path n).advance

abbrev overlap (n : ℕ) := ((path a b n).board.T S).Space
abbrev positive (n : ℕ) := ((path a b n).board.homology true S).Space

def crossPath (n : ℕ) :
    overlap a b n.succ ≃ₗ[S] ((path a b n).board.L S).Space :=
  ((path a b n).board.cross S).symm

def oppositePath (n : ℕ) :
    ((path a b n.succ).board.L S).Space ≃ₗ[S] ((path a b n).board.D S).Space :=
  ((path a b n).board.opposite S).symm

def exchangePath (n : ℕ) :
    ((path a b n.succ).board.D S).Space ≃ₗ[S] ((path a b n).board.K S).Space :=
  ((path a b n).board.exchange S).symm

def centerPath (n : ℕ) :
    ((path a b n.succ).board.K S).Space ≃ₗ[S] ((path a b n).board.W S).Space :=
  ((path a b n).board.center S).symm

def unroll (n : ℕ) :
    overlap a b n.succ.succ.succ.succ ≃ₗ[S] ((path a b n).board.W S).Space :=
  (crossPath a b n.succ.succ.succ).trans
    ((oppositePath a b n.succ.succ).trans ((exchangePath a b n.succ).trans (centerPath a b n)))

namespace RegularPair

variable {a b} (r : RegularPair a b)

def evenHom (r : RegularPair a b) : (n : ℕ) → n % 2 = 0 → positive a b n ≃ₗ[S] Residue a b
  | 0, _ => r.first_iso
  | 1, e => by contradiction
  | n+2, he => ((path a b n).board.twice S).trans (evenHom r n (by omega))

include r in
theorem oddHom : ∀ n : ℕ, n % 2 = 1 → ∀ z : positive a b n, z = 0
  | 0, he => by contradiction
  | 1, _ => by
    intro z
    apply ((origin a b).period true S).injective
    exact (r.second_zero _).trans (map_zero ((origin a b).period true S)).symm
  | n+2, he => by
    intro z
    apply ((path a b n).board.twice S).injective
    exact (oddHom n (by omega) _).trans (map_zero ((path a b n).board.twice S)).symm

include r in
theorem centralOnPath : ∀ n : ℕ, Function.Surjective ((path a b n).board.centralMap S)
  | 0 => r.first_center
  | 1 => fun z => ⟨0,by rw [map_zero]; exact (r.oddHom 1 rfl z).symm⟩
  | n+2 => (path a b n).board.central_advance S (centralOnPath n)

def fourEven (r : RegularPair a b) (n : ℕ) (e : n % 2 = 0) :
    overlap a b n.succ.succ.succ.succ ≃ₗ[S] (Residue a b × overlap a b n) := by
  let f := path a b n
  exact (unroll a b n).trans
    ((kernelSplit (corner a b) _ (r.centralOnPath n)
      (f.board.kill_corner f.left f.right) (r.evenHom n e)).symm.trans
      ((LinearEquiv.refl S _).prodCongr
        (f.board.kernelEquiv S (r.centralOnPath n.succ)).symm))

def fourOdd (r : RegularPair a b) (n : ℕ) (e : n % 2 = 1) :
    overlap a b n.succ.succ.succ.succ ≃ₗ[S] overlap a b n := by
  let p := (path a b n).board
  have he : (p.centralMap S).ker = ⊤ := by
    ext
    exact iff_of_true (r.oddHom n e _) Submodule.mem_top
  exact (unroll a b n).trans ((Submodule.topEquiv.symm.trans
    (LinearEquiv.ofEq _ _ he.symm)).trans (p.kernelEquiv S (r.centralOnPath n.succ)).symm)

end RegularPair

end PrismArcs

end
end CommutingLifts
