module

public import PricePlane.Uniform

/-!
# Tensor entries at a split

One branch applies the upper route and the other applies the lower
route to the same arbitrary array. A fresh pair of exterior indices
is appended at every split. Old auxiliary indices are never dropped
or identified when a subsequent split acts on the same coordinate.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype Real

def column {B : Type*} [DecidableEq B] [Fintype B] (s : B) (a : ℂ) :
    EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun t => if s = t then a / ↑(√(card B : ℝ)) else 0

theorem column_sum {B : Type*} [DecidableEq B] [Fintype B] [Nonempty B] (a : ℂ) :
    ∑ s : B, ‖column s a‖ ^ 2 = ‖a‖ ^ 2 := by
  have hp : (0 : ℝ) < card B := by exact_mod_cast card_pos (α := B)
  have he (s : B) : ‖column s a‖ ^ 2 = ‖a‖^2 / card B := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Fintype.sum_eq_single s]
    · simp [column,div_pow,sq_sqrt hp.le]
    · intro t h
      simp [column,Ne.symm h]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

namespace Geometry

variable {I : Type*} (G : Geometry I) (n : ℕ)

abbrev Letter (i : I) := Fin (G.d i ^ n)
abbrev Aux (i : I) (k : ℕ) := Layer (G.Letter n i) (k+1)
abbrev Index := (i : I) → G.Letter n i
abbrev Signal (A : Type*) := A → G.Index n → ℂ
abbrev Extra (i : I) (k : ℕ) (A : Type*) := A × G.Aux n i k × G.Aux n i k

theorem aux_pos {i : I} {k : ℕ} (hk : k+2 ≤ G.d i ^ n) :
    0 < card (G.Aux n i k) := by
  unfold Aux Letter
  rw [layer_card,card_fin]
  exact Nat.choose_pos (by omega)

variable {A : Type*}

def tag (i : I) (k : ℕ) (X : G.Signal n A) : G.Signal n (G.Extra n i k A) :=
  fun ⟨a,s,t⟩ x => column s (X a x) t

theorem tag_energy {i : I} {k : ℕ} (hk : k+2 ≤ G.d i ^ n) (X : G.Signal n A)
    (a : A) (x : G.Index n) :
    ∑ s, ∑ t, ‖G.tag n i k X (a,s,t) x‖ ^ 2 = ‖X a x‖ ^ 2 := by
  let _ := card_pos_iff.mp (G.aux_pos n hk)
  simpa only [tag,PiLp.norm_sq_eq_of_L2] using
    (column_sum (B := G.Aux n i k) (X a x))

variable [DecidableEq I]

def part (i : I) (k : ℕ) (b : Bool) (X : G.Signal n A) : G.Signal n (G.Extra n i k A) :=
  fun ⟨a,s,t⟩ x =>
    let v := fun h => column s (X a (Function.update x i h))
    (if b then lowerRoute k v else upperRoute k v) (x i) t

theorem reassemble (i : I) (k : ℕ) (X : G.Signal n A) :
    G.part n i k false X + G.part n i k true X = G.tag n i k X := by
  funext ⟨a,s,t⟩ x
  let v := fun h => column s (X a (Function.update x i h))
  have h := congrArg (fun w => w (x i) t) (routes_sum k v)
  simpa [part,tag,v] using h

end Geometry
end PhasePrices.Plane
