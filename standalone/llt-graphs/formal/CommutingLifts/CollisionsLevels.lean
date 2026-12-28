module
public import CommutingLifts.CollisionsNatural

/-!
# Ranks, independence of the permitted pair parameter, and the separated fiber
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


open Filtered

theorem level_rank (hc : Function.Injective D.c) {π : Part s} {u : T → K}
    (hu : RegularAt D u π) (n : ℕ) :
    Module.finrank K (levels D A u π n) = Fintype.card {i // D.w A π i ≤ n} :=
  low_rank _ _ (inject_scalar D A hc hu) n

theorem levels_mono (π : Part s) (u : T → K) : Monotone (levels D A u π) :=
  low_mono _ _

/-- The same pair filtration is read off at every point off its diagonal. -/
theorem flag_at (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (e : Edge T) {u : T → K} (hu : RegularAt D u (onePair D.c e)) (n : ℕ) :
    flag D A K e n = levels D A u (onePair D.c e) n := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    have hm := (flag_test D A hc hg e n v).mp hv
    have he (i) : (Filtered.lift (delta K e) n v i).IsHomogeneous n := by
      unfold Filtered.lift delta
      simpa only [one_mul,add_zero] using
        (((isHomogeneous_X K e.val.1).sub (isHomogeneous_X K e.val.2)).pow n).mul
          (isHomogeneous_C T (v i))
    have hx := evaluate D A hc _ u hm he
    have hn : (u e.val.1 - u e.val.2) ^ n ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (hu e ((unique_pair hc _ _).mpr rfl)))
    have hf : eval u ∘ Filtered.lift (delta K e) n v =
        ((u e.val.1 - u e.val.2) ^ n) • v := by
      funext i
      simp [Filtered.lift,delta]
    rw [hf] at hx
    exact (Submodule.smul_mem_iff _ hn).mp hx
  · exact (level_rank D A hc (pair_point D (K := K) hc e) n).trans
      (level_rank D A hc hu n).symm

/-- All points give the same separated module. -/
theorem bottom_at (hc : Function.Injective D.c) (u v : T → K) (n m : ℕ) :
    levels D A u ⊥ n = levels D A v ⊥ m := by
  have he : scalar D A u ⊥ = scalar D A v ⊥ := by
    rw [scalar,scalar,frame_bot]
    apply Matrix.ext
    intro w i
    rw [Matrix.map_apply,Matrix.map_apply,constant (bot_homogeneous D A hc w i),eval_C,eval_C]
  unfold levels
  rw [he,full _ _ n (fun i => (bot_degree D A hc i).trans_le (Nat.zero_le _)),
    full _ _ m (fun i => (bot_degree D A hc i).trans_le (Nat.zero_le _))]

end Bridge

end Collisions

end
end CommutingLifts
