module
public import CommutingLifts.CommonGraphsHeads

/-!
# Cancellation of the exceptional terms in a two-row alternant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Cuts
variable {n : ℕ}

structure Endpoints (n : ℕ) where
  a : Fin n
  b : Fin n
  z : Fin n
  before : Finset (Fin n)
  ab : a < b
  bz : b < z
  small : ∀ i ∈ before, i < a
  all : (univ : Finset (Fin n)) = insert z (insert b (insert a before))

namespace Endpoints

def lastThree (h : 3 ≤ n) : Endpoints n where
  a := ⟨n-3,by omega⟩
  b := ⟨n-2,by omega⟩
  z := ⟨n-1,by omega⟩
  before := univ.filter fun i => i.val < n-3
  ab := by simp; omega
  bz := by simp; omega
  small := by exact fun i hi => (mem_filter.mp hi).2
  all := by ext i; simp [Fin.ext_iff]; omega

variable (E : Endpoints n)
abbrev through := insert E.a E.before
abbrev almost := insert E.b E.through

theorem az : E.a < E.z := E.ab.trans E.bz

theorem first : E.a ∉ E.before := fun h => (E.small _ h).false

theorem through_lt (i : Fin n) (h : i ∈ E.through) : i < E.b := by
  rcases mem_insert.mp h with rfl|h
  · exact E.ab
  exact (E.small _ h).trans E.ab

theorem second : E.b ∉ E.through := fun h => (E.through_lt _ h).false

theorem almost_lt (i : Fin n) (h : i ∈ E.almost) : i < E.z := by
  rcases mem_insert.mp h with rfl|h
  · exact E.bz
  exact (E.through_lt _ h).trans E.bz

theorem last : E.z ∉ E.almost := fun h => (E.almost_lt _ h).false

theorem at_end (i : Fin n) : i ∈ E.almost ∨ i = E.z := by
  have hi := mem_univ i
  rw [E.all,mem_insert] at hi
  exact hi.symm

variable (A : Attacks n) (c : Labels n)

theorem final_out : out A c E.z = 0 := by
  refine sum_eq_zero fun j _ => fee_zero A c ?_
  rcases E.at_end j with h|rfl
  · exact (E.almost_lt _ h).le
  exact le_rfl

theorem penult : out A c E.b = fee A c E.b E.z := by
  unfold out
  rw [E.all,sum_insert E.last]
  refine add_eq_left.mpr (sum_eq_zero fun j hj => fee_zero A c ?_)
  rcases mem_insert.mp hj with rfl|hj
  · exact le_rfl
  exact (E.through_lt _ hj).le

theorem third_out : out A c E.a = fee A c E.a E.z + fee A c E.a E.b := by
  unfold out
  rw [E.all,sum_insert E.last,sum_insert E.second]
  refine congrArg (_ + ·) (add_eq_left.mpr (sum_eq_zero fun j hj => fee_zero A c ?_))
  rcases mem_insert.mp hj with rfl|hj
  · exact le_rfl
  exact (E.small _ hj).le

theorem move (ha : Interval A) {i : Fin n} (hi : i < E.b) :
    (X ^ (graph A {i,E.z}).score c + X ^ (graph A {i,E.b}).score c : ℤ[X]) =
      X ^ out A c i + X ^ (clipped A i E.b E.z).score c := by
  have h₁ := double A c (hi.trans E.bz)
  have h₂ := double A c hi
  have h₃ := restore A c hi E.bz
  rw [E.final_out A c] at h₁
  rw [E.penult A c] at h₂
  by_cases h : fee A c i E.z = 0
  · rw [h,add_zero,add_zero] at h₁
    rw [h,add_zero] at h₃
    rw [h₁,h₃]
  have e := close_fee A c ha hi E.bz h
  have he : (graph A {i,E.b}).score c = out A c i := by omega
  have hc : (graph A {i,E.z}).score c = (clipped A i E.b E.z).score c := by omega
  rw [he,hc,add_comm]

theorem drop : (clipped A E.a E.b E.z).score c = out A c E.b := by
  have h := double A c E.ab
  have k := restore A c E.ab E.bz
  rw [E.third_out A c] at h
  omega

theorem corner (ha : Interval A) :
    (X ^ (graph A {E.a,E.z}).score c + X ^ (graph A {E.a,E.b}).score c +
      X ^ (graph A {E.b,E.z}).score c : ℤ[X]) =
    X ^ out A c E.a + X ^ out A c E.b + X ^ out A c E.z := by
  have h := double A c E.bz
  rw [E.penult A c,E.final_out A c] at h
  rw [E.move A c ha E.ab,E.drop A c,E.final_out A c,
    show (graph A {E.b,E.z}).score c = 0 by omega]

end Endpoints
end Cuts

end CommonGraphs

end
end CommutingLifts
