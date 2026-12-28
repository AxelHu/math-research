module
public import CommutingLifts.ModularDefectWindow

/-!
# Rank identities at every degree for a linear matrix factorization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

variable {K I J L : Type*} [Field K] {d : I → ℕ} {e : J → ℕ} {h : L → ℕ}

/-- A factorization evaluated on its vanishing hyperplane. The two exactness
conditions will be obtained by differentiating in one transverse coordinate. -/
structure Step (K : Type*) [Field K] (d : I → ℕ) (e : J → ℕ) where
  back : (J → K) →ₗ[K] (I → K)
  up : (I → K) →ₗ[K] (J → K)
  into_back : ∀ k, (window K e k).map back ≤ window K d k
  into_up : ∀ k, (window K d k).map up ≤ window K e (k+1)
  exact_up : ∀ k, (window K d k ⊓ LinearMap.ker up) = (window K e k).map back
  exact_back : ∀ k, (window K e (k+1) ⊓ LinearMap.ker back) = (window K d k).map up

namespace Step

variable [Fintype I] [Fintype J] [Fintype L] (S : Step K d e) (T : Step K e h)

def forward (k : ℕ) := finrank K ((window K d k).map S.up)
def backward (k : ℕ) := finrank K ((window K e k).map S.back)

omit [Fintype J] in
theorem start : S.forward 0 = 0 := by
  simp [forward, window_zero]

omit [Fintype J] in
theorem before (k : ℕ) : S.forward k + S.backward k = count d k := by
  unfold forward backward
  rw [← S.exact_up, rank_restriction, window_rank]

omit [Fintype I] in
theorem after (k : ℕ) : S.forward k + S.backward (k+1) = count e (k+1) := by
  unfold forward backward
  rw [← S.exact_back, add_comm, rank_restriction, window_rank]

theorem change (k : ℕ) :
    S.forward (k+1) + count e (k+1) = S.forward k + count d (k+1) := by
  rw [← S.after k, ← S.before (k+1)]
  omega

/-- Transversality on the full fiber bounds the sum of the images of
the two cutoffs. Their shifts are different. -/
theorem compare (hd : Disjoint (LinearMap.range S.up) (LinearMap.range T.back))
    (k : ℕ) : S.forward k ≤ T.forward (k+1) := by
  let U := (window K d k).map S.up
  let V := (window K h (k+1)).map T.back
  have di : Disjoint U V := by
    refine hd.mono ?_ ?_
    · rw [← Submodule.map_top]; exact Submodule.map_mono le_top
    · rw [← Submodule.map_top]; exact Submodule.map_mono le_top
  have hle : U ⊔ V ≤ window K e (k+1) := sup_le (S.into_up k) (T.into_back (k+1))
  have p := Submodule.finrank_mono hle
  rw [window_rank,← T.before (k+1)] at p
  have q := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [disjoint_iff.mp di,finrank_bot,add_zero] at q
  rw [q] at p
  exact Nat.le_of_add_le_add_right p

theorem stable (hd : Disjoint (LinearMap.range S.up) (LinearMap.range T.back))
    (hs : LinearMap.range S.up ⊔ LinearMap.range T.back = ⊤)
    {k : ℕ} (hi : ∀ i, d i < k) (hj : ∀ j, e j < k+1) (hl : ∀ l, h l < k+1) :
    S.forward k = T.forward (k+1) := by
  have q := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range S.up)
    (LinearMap.range T.back)
  rw [disjoint_iff.mp hd,finrank_bot,add_zero,hs] at q
  have p := T.before (k+1)
  rw [← window_rank e K (k+1),window_all _ hj] at p
  unfold backward at p
  rw [window_all _ hl,Submodule.map_top] at p
  have u : S.forward k = finrank K (LinearMap.range S.up) := by
    rw [forward,window_all _ hi,Submodule.map_top]
  rw [u]
  exact Nat.add_right_cancel (q.symm.trans p.symm)

end Step

end ModularDefect

end
end CommutingLifts
