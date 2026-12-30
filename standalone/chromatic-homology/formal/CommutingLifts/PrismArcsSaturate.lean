module
public import CommutingLifts.PrismArcsEndpoint
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The four endpoint ideals are saturated over the ground ring, even with zero divisors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

open scoped nonZeroDivisors

/-- Conditions ensuring torsion-free one-coordinate quotients. -/
structure Sat (p : Board R) (r : R) : Prop where
  plain : IsLeftRegular r
  X : ∀ z, p.x ∣ r * z → p.x ∣ z
  Y : ∀ z, p.y ∣ r * z → p.y ∣ z
  U : ∀ z, p.u ∣ r * z → p.u ∣ z
  V : ∀ z, p.v ∣ r * z → p.v ∣ z

theorem sat_step {r : R} (e : p.Sat r) : p.up.Sat (p.inc r) where
  plain := by
    intro z w eq
    change p.inc r * z = p.inc r * w at eq
    rw [inc_mul,inc_mul] at eq
    exact Step.ext (e.plain (congrArg Step.f eq)) (e.plain (congrArg Step.g eq))
      (e.plain (congrArg Step.h eq))
  X z hz := by
    rw [dvd_X,inc_mul] at hz
    rw [dvd_X]
    refine ⟨e.V _ ?_,e.X _ hz.2⟩
    rw [mul_sub,mul_left_comm r p.x]
    exact hz.1
  Y z hz := by
    rw [dvd_Y,inc_mul] at hz
    rw [dvd_Y]
    refine ⟨e.U _ ?_,e.Y _ hz.2⟩
    rw [mul_sub,mul_left_comm r p.y]
    exact hz.1
  U z hz := by
    rw [dvd_u,inc_mul] at hz
    rw [dvd_u]
    refine ⟨e.plain ?_,e.Y _ hz.2.1,e.U _ hz.2.2⟩
    change r * z.f = r * (p.V * z.g)
    rw [mul_left_comm r p.V]
    exact hz.1
  V z hz := by
    rw [dvd_v,inc_mul] at hz
    rw [dvd_v]
    refine ⟨e.plain ?_,e.X _ hz.2.1,e.V _ hz.2.2⟩
    change r * z.f = r * (p.U * z.h)
    rw [mul_left_comm r p.U]
    exact hz.1

theorem sat_path (a b : R) (r : R⁰) (n : ℕ) :
    (path a b n).board.Sat (algebraMap R (path a b n).R r) := by
  induction n with
  | zero =>
    change (origin a b).Sat r.val
    have h : ∀ z, (0 : R) ∣ r.val * z → 0 ∣ z := by simp
    exact ⟨(isRegular_iff_mem_nonZeroDivisors.mpr r.property).left,
      h,h,by simp [u,origin],by simp [v,origin]⟩
  | succ n ih => exact (path a b n).board.sat_step ih

variable (S : Type*) [CommRing S] [Algebra S R]

abbrev Closed := R ⧸ (p.T S).lo

/-- The map from the overlap quotient to the actual closing equations. -/
def realize : (p.T S).Space →ₗ[S] p.Closed S :=
  (p.T S).relations.liftQ ((p.T S).lo.mkQ.comp (p.T S).hi.subtype)
    (fun _ hz => (Submodule.Quotient.mk_eq_zero _).mpr hz)

theorem realize_apply (z : (p.T S).hi) :
    p.realize S ((p.T S).cls z) = (p.T S).lo.mkQ z := rfl

theorem realize_injective : Function.Injective (p.realize S) := by
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro z hz
  obtain ⟨w,rfl⟩ := (p.T S).onto z
  exact ((p.T S).exact w).mpr ((Submodule.Quotient.mk_eq_zero (p.T S).lo).mp hz)

theorem capture (sat : ∀ r : S⁰, p.Sat (algebraMap S R r)) :
    Submodule.torsion S (p.Closed S) ≤ (p.realize S).range := by
  intro z hz
  obtain ⟨r,hr⟩ := (Submodule.mem_torsion_iff _).mp hz
  obtain ⟨a,rfl⟩ := (p.T S).lo.mkQ_surjective z
  rw [Submonoid.smul_def,← map_smul, Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    Algebra.smul_def] at hr
  have he := (p.T_dvd S _).mp (p.T_le S hr)
  have ha := (p.T_dvd S a).mpr ⟨(sat r).X a he.1,(sat r).Y a he.2⟩
  exact ⟨(p.T S).cls ⟨a,ha⟩,rfl⟩

end Board

end PrismArcs

end
end CommutingLifts
