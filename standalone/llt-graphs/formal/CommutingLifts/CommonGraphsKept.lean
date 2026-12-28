module
public import CommutingLifts.CommonGraphsCuts
public import CommutingLifts.CommonGraphsOrder
public import CommutingLifts.CommonGraphsProjection

/-!
# Conditioning with the full family and all vertex positions retained
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {n k : ℕ}

def Bag.kept (P : Bag (Fin (n+2)) R) (σ : Perm (Fin (n+2))) : Bag (Fin n) R where
  I := {i : P.I // (P.graph i).Adj (σ 0) (σ 1)}
  finite := inferInstanceAs (Fintype {i : P.I // (P.graph i).Adj (σ 0) (σ 1)})
  graph i := (P.graph i.val).pull (others σ)
  weight i := P.weight i.val
  pos i := P.pos i.val

theorem observe_cut (G : Net (Fin (n+2))) (σ : Perm (Fin (n+2))) (c : Labels n)
    (b : Bool) :
    G.observe (rename σ (cut c b)) =
      (if b then G.entries (σ 0) (σ 1) else 0) + (G.pull (others σ)).observe c := by
  rw [observe,internal_rename,internal_cut]
  simp only [entries_edge]
  rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem adjust (G : Net (Fin (n+2))) (σ : Perm (Fin (n+2)))
    (c : Labels n) (a : R) :
    C a * X ^ G.observe (rename σ (cut c true)) -
      C a * X ^ G.observe (rename σ (cut c false)) =
    (X-1) * (if G.Adj (σ 0) (σ 1) then C a * X ^ (G.pull (others σ)).observe c else 0) := by
  rw [observe_cut,observe_cut]
  by_cases h : G.Adj (σ 0) (σ 1)
  · simp [entries,h,pow_add]
    ring
  simp [entries,h]

variable {P : Bag (Fin (n+2)) R} {σ : Perm (Fin (n+2))}

theorem reduce (c : Labels n) (k : ℕ) :
    profile (complete (n+2)) (k+1) (cut c true) -
      profile (complete (n+2)) (k+1) (cut c false) =
    (X-1) * profile (tail (complete (n+2))) k c := by
  by_cases hk : k = 0
  · subst k
    simpa [profile,Cuts.at_zero] using slice_step (complete (n+2)) rfl c 0
  exact profile_step _ rfl _ _ hk

theorem Full.after (h : Full P (k+1)) (hσ : Extract σ) :
    Full (P.kept σ) k := by
  intro c
  have he (b : Bool) : (profile (complete (n+2)) (k+1) (cut c b)).map
      (Int.castRingHom R) =
      ∑ i : P.I, C (P.weight i) * X ^ (P.graph i).observe (rename σ (cut c b)) := by
    have ht := h (rename σ (cut c b))
    rw [profile_transport _ _ _ (hσ.ordered c b)] at ht
    exact ht
  have ht := congrArg (Polynomial.map (Int.castRingHom R))
    (reduce c k)
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_one,he,he,← sum_sub_distrib] at ht
  apply mul_left_cancel₀ (show (X-1 : R[X]) ≠ 0 by simpa using (X_sub_C_ne_zero (1:R)))
  change (X-1) * (profile (tail (complete (n+2))) k c).map _ = _
  rw [← ht]
  simp only [adjust]
  rw [← mul_sum,← sum_filter]
  congr 1
  exact sum_subtype _ (fun i => mem_filter.trans (and_iff_right (mem_univ i))) _

theorem pull_mass (P : Bag (Fin (n+2)) R) (σ : Perm (Fin (n+2)))
    (F : ℕ → ℕ) :
    (P.kept σ).mass (fun G => F (G.size univ)) =
      P.mass (fun G => if G.Adj (σ 0) (σ 1) then F (G.size (drop univ (σ 0) (σ 1))) else 0) := by
  unfold Bag.mass
  symm
  simp only [apply_ite Nat.cast,Nat.cast_zero,mul_ite,mul_zero]
  rw [← sum_filter]
  let pred := fun i => (P.graph i).Adj (σ 0) (σ 1)
  rw [sum_subtype _ (fun i => (show i ∈ univ.filter pred ↔ pred i by simp))]
  refine sum_congr rfl fun i _ => ?_
  dsimp [Bag.kept]
  rw [pull_size _ (others_inj σ),others_image]

end Net

end CommonGraphs

end
end CommutingLifts
