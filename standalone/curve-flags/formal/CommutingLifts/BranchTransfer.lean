module
public import CommutingLifts.BranchTelescope

/-!
# Transposition of the smooth-branch specialization over a finite field
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Branch

open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V]
variable {R : Type*} [CommRing R]

omit [Fintype K] [Fintype V] in
lemma codimension_split (D T : Submodule K V) :
    finrank K ↥(T ⊓ D) + diff ⊤ D =
    finrank K T + diff ⊤ (D ⊔ T) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq T D
  rw [sup_comm T D] at h
  have := Submodule.finrank_mono (show D ≤ (⊤ : Submodule K V) from le_top)
  have := Submodule.finrank_mono (show D ⊔ T ≤ (⊤ : Submodule K V) from le_top)
  unfold diff
  omega

omit [Fintype K] [Fintype V] [FiniteDimensional K V] in
lemma stable_section {z : V →ₗ[K] V} {D T : Submodule K V}
    (st : Stable z T) (h : LinearMap.range z ≤ D) :
    Stable z (T ⊓ D) := by
  intro x hx
  exact ⟨st hx.1, h (LinearMap.mem_range_self z x)⟩

/-- Sum the contribution of all modifications, changing order so that
the semisimple quotient is chosen first. -/
theorem transpose_sum (z : V →ₗ[K] V) (nil : ∀ x, ∃ n : ℕ, z^[n] x = 0)
    (T : Submodule K V) (st : Stable z T) (a Y : R) :
    ∑ U ∈ interval ⊥ T,
      cycleWeight z Y U *
        exterior (Fintype.card K : R) (a*Y) (diff ⊤ (U ⊔ LinearMap.range z)) =
    Y ^ finrank K T *
      markedSum a Y (LinearMap.range z) (LinearMap.range z ⊔ T) ⊤ := by
  let Z := LinearMap.range z
  let q := (Fintype.card K : R)
  let f (U D : Submodule K V) := cycleWeight z Y U * term q (a*Y) (diff ⊤ D)
  have reform (U : Submodule K V) :
      cycleWeight z Y U * exterior q (a*Y) (diff ⊤ (U ⊔ Z)) =
      ∑ D ∈ (interval Z ⊤).filter (fun D => U ≤ D), f U D := by
    have eq : (interval Z ⊤).filter (fun D => U ≤ D) = interval (U ⊔ Z) ⊤ := by
      ext D
      simp only [mem_filter, mem_interval, le_top, and_true, sup_le_iff]
      exact and_comm
    rw [eq, ← ordinary_sum _ le_top, mul_sum]
  rw [sum_congr rfl (fun U _ => reform U),
    interchange _ _ (fun U D => U ≤ D) f, markedSum, mul_sum]
  apply sum_congr rfl
  intro D hd
  have zd : Z ≤ D := (mem_interval.mp hd).1
  have eq : (interval ⊥ T).filter (fun U => U ≤ D) = interval ⊥ (T ⊓ D) := by
    ext U
    simp only [mem_filter, mem_interval, le_inf_iff, bot_le, true_and]
  have ds : D ⊔ (LinearMap.range z ⊔ T) = D ⊔ T := by
    rw [← sup_assoc, sup_eq_left.mpr zd]
  dsimp only [f]
  rw [eq, ← sum_mul, telescope z nil Y (stable_section st zd), poly, ds]
  change Y ^ _ * term q (a * Y) _ = Y ^ _ * (term q a _ * Y ^ _)
  rw [term, term, mul_pow]
  calc
    _ = Y ^ (finrank K ↥(T ⊓ D) + diff ⊤ D) * (a ^ diff ⊤ D * q ^ ((diff ⊤ D).choose 2)) := by
          rw [pow_add]
          ring
    _ = _ := by rw [codimension_split, pow_add]; ring

/-- The free-parameter incidence identity of the smooth branch formula.
The scalar Y is not assumed to be the field size. -/
theorem free_parameter (z : V →ₗ[K] V) (nil : ∀ x, ∃ n : ℕ, z^[n] x = 0)
    (T : Submodule K V) (st : Stable z T) (a Y : R) :
    let q := (Fintype.card K : R)
    let Z := LinearMap.range z
    let i := diff ⊤ (Z ⊔ T)
    ∑ U ∈ interval ⊥ T,
      cycleWeight z Y U * exterior q (a*Y) (diff ⊤ (U ⊔ Z)) =
    Y ^ finrank K T * (exterior q (a*Y) i * exterior q (a*q^i) (diff (Z ⊔ T) Z)) := by
  dsimp only
  rw [transpose_sum z nil T st a Y, marked_evaluation _ _ le_sup_left le_top]

lemma fork (q a Y : R) (i : ℕ) (special : Y = q ∨ i ≤ 1) :
    (1+a) * exterior q (a*Y) i = exterior q a i * (1+a*Y^i) := by
  rcases special with rfl | small
  · rw [← exterior_succ]
    unfold exterior
    rw [prod_range_succ]
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [exterior]

/-- Both specializations after restoring the one-dimensional factor. -/
theorem transfer (z : V →ₗ[K] V) (nil : ∀ x, ∃ n : ℕ, z^[n] x = 0)
    (T : Submodule K V) (st : Stable z T) (a Y : R)
    (special : Y = (Fintype.card K : R) ∨ diff ⊤ (LinearMap.range z ⊔ T) ≤ 1) :
    let q := (Fintype.card K : R)
    let Z := LinearMap.range z
    (1+a) * (∑ U ∈ interval ⊥ T,
      cycleWeight z Y U * exterior q (a*Y) (diff ⊤ (U ⊔ Z))) =
    Y ^ finrank K T * exterior q a (diff ⊤ Z) * (1+a*Y ^ diff ⊤ (Z ⊔ T)) := by
  let Z := LinearMap.range z
  dsimp only
  have e := free_parameter z nil T st a Y
  dsimp only at e
  have h : diff ⊤ Z = diff ⊤ (Z ⊔ T) + diff (Z ⊔ T) Z :=
    (diff_add le_sup_left le_top).symm
  rw [e, h, exterior_add]
  have hk := fork (Fintype.card K : R) a Y (diff ⊤ (Z ⊔ T)) special
  rw [mul_left_comm, ← mul_assoc (1+a), hk]
  ring

end Branch

end
end CommutingLifts
