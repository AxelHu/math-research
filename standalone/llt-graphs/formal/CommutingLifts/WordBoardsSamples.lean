module
public import CommutingLifts.WordBoardsProducts

/-!
# All height assignments simultaneously satisfy the monic comparisons
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift

abbrev Board (n : ℕ) (d : Bounds (Labels n)) := {x // Points n d x}

theorem exists_point {n : ℕ} (d : Bounds (Labels n)) (hd : Tight d) :
    Nonempty (Board n d) :=
  ⟨⟨d (base n),fun i j => by have := hd.tri (base n) i j; omega,hd.diag _⟩⟩

def heightIndex (n : ℕ) (t : Parents n) (d : Bounds (Labels n)) (hd : Tight d)
    (hc : center d (potential n t)) :
    Board n d ≃ Index n (width d) :=
  (compression n d hd).trans (Equiv.subtypeEquivRight (fun a =>
    centered_iff n d hd (potential n t) hc a))

variable {I K : Type*} [CommRing K]

def table (u v : K) (n : ℕ) (t : Parents n) (d : Bounds (Labels n)) :
    Coordinates n → Board n d → K := fun a x => colour u v n t x.val a

theorem pointwise_dvd {D E : (I → K)[X]} (h : D.Monic)
    (he : ∀ x : I, D.map (Pi.evalRingHom (fun _ : I => K) x) ∣
      E.map (Pi.evalRingHom (fun _ : I => K) x)) : D ∣ E := by
  rw [← modByMonic_eq_zero_iff_dvd h]
  ext i x
  have t := (modByMonic_eq_zero_iff_dvd (h.map _)).mpr (he x)
  rw [← map_modByMonic _ h] at t
  have s := congrArg (fun p : K[X] => p.coeff i) t
  simp only [coeff_map, coeff_zero] at s
  rw [coeff_zero]
  exact s

theorem const_map (I : Type*) (x : I) :
    (Pi.evalRingHom (fun _ : I => K) x).comp (algebraMap K (I → K)) = RingHom.id K := by
  ext a
  rfl

section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- Literal equations, with no hypothesis about distinct roots or reducedness. -/
def holds (K : R[X]) (t : Parents n) (d : Bounds (Labels n)) (z : Coordinates n → R) : Prop :=
  (∀ i, eval (z i) K = 0) ∧ ∀ i j, K^(-d j i).toNat * branch n t z i ∣
    K^(d j i).toNat * branch n t z j

theorem holds.map {K : R[X]} {t : Parents n} {d : Bounds (Labels n)} {z : Coordinates n → R}
    (h : holds K t d z) (f : R →+* S) : holds (K.map f) t d (f ∘ z) := by
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · rw [Function.comp_apply, eval_map, eval₂_at_apply, h.1, map_zero]
  · simpa only [Polynomial.map_mul, Polynomial.map_pow, branch_map] using
      Polynomial.map_dvd f (h.2 i j)

theorem holds.fits [Nontrivial R] {K : R[X]} {t : Parents n} {d : Bounds (Labels n)}
    {z : Coordinates n → R} (h : holds K t d z) (hd : Tight d) (hc : center d (potential n t)) :
    fits n K t z (width d) := by
  refine ⟨h.1,fun i j => ⟨(-d j i).toNat,(d j i).toNat,?_,h.2 i j⟩⟩
  rw [depth_eq, depth_eq]
  have e := hc i j
  unfold potential at e
  have b := hd.width_eq i j
  omega

end

theorem table_holds (u v : K) (n : ℕ) (t : Parents n) (d : Bounds (Labels n))
    (hl : linked n t d) (hc : center d (potential n t)) :
    holds ((quad u v).map (algebraMap K (Board n d → K))) t d (table u v n t d) := by
  constructor
  · intro i
    funext x
    have e := colour_values u v n t x.val i
    simp only [quad, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, eval_mul, eval_sub,
      eval_X, eval_C, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
    change (colour u v n t x.val i - u) * (colour u v n t x.val i - v) = 0
    rcases e with h | h <;> simp [h]
  · intro i j
    apply pointwise_dvd ((((monic_quad u v).map _).pow _).mul (branch_monic _ _ _ _))
    intro x
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_map, const_map,
      Polynomial.map_id, branch_map]
    exact height_dvd u v n t d hl hc x.val x.property i j

theorem samples [Nontrivial K] (u v : K) (n : ℕ) (t : Parents n) (d : Bounds (Labels n))
    (hd : Tight d) (hl : linked n t d) (hc : center d (potential n t)) :
    fits n ((quad u v).map (algebraMap K (Board n d → K))) t (table u v n t d) (width d) := by
  let _ := exists_point d hd
  exact (table_holds u v n t d hl hc).fits hd hc

end WordBoards

end
end CommutingLifts
