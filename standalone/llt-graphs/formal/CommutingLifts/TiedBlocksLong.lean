module
public import CommutingLifts.TiedBlocksAssembly

/-!
# Long blocks, repeated colors and the degree-one pencil
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K D G : Type*} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup G] [Module K G]

namespace Pencil

variable (L : Pencil K D G)

theorem rank_front [FiniteDimensional K D] [FiniteDimensional K G] (l : ℕ) :
    finrank K (range ((front l).comp L.p)) + L.k l = l * finrank K D := by
  have hf : range L.p ⊔ ker (front (K := K) l) = L.lat l := by
    ext f
    rw [Submodule.mem_sup, L.mem_lat]
    constructor
    · rintro ⟨_,⟨m,rfl⟩,q,hq,rfl⟩
      exact ⟨m,_,by rw [shift_skip (mem_ker.mp hq)]⟩
    · rintro ⟨m,w,rfl⟩
      exact ⟨_,⟨m,rfl⟩,_,mem_ker.mpr (front_shift ..),rfl⟩
  have hr := residual L.p (front (K := K) l) ((range (L.t^l)).mkQ.comp L.g) (front_surj _)
    ((Submodule.mkQ_surjective _).comp L.surj)
    (by rw [ker_comp,Submodule.ker_mkQ];exact hf)
  have hh := (range ((front l).comp L.p)).finrank_quotient_add_finrank
  rw [hr,add_comm,Module.finrank_pi_fintype] at hh
  simpa [k] using hh

theorem initial_shift (a u : ℕ) (f : ℕ → D) :
    front (K := K) a ((v (K := K)^u) f) = 0 ↔ front (K := K) (a-u) f = 0 := by
  rw [front_zero,front_zero]
  constructor
  · intro h i hi
    exact (congrFun (skip_shift (K := K) u f) i).symm.trans (h (i+u) (by omega))
  · intro h i hi
    by_cases hx : i < u
    · exact v_low u _ hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hx)
    rw [add_comm u k]
    exact (congrFun (skip_shift (K := K) u f) k).trans (h k (by omega))

def long (a u : ℕ) : (ℕ → D) →ₗ[K] (Fin a → D) :=
  (front a).comp ((v^u).comp L.p)

theorem long_size [FiniteDimensional K D] [FiniteDimensional K G] (a u : ℕ) :
    finrank K (range (L.long a u)) + L.k (a-u) = (a-u) * finrank K D := by
  rw [← L.rank_front]
  exact congrArg (· + _) (imageSize _ _ (fun m => initial_shift a u (L.p m)))

theorem long_test (a u : ℕ) (z : ℕ → D) :
    front (K := K) a z ∈ range (L.long a u) ↔
      z ∈ range ((v (K := K)^u).comp L.p) ⊔ range (v (K := K)^a) := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨m,hm⟩
    let w := (v (K := K)^u) (L.p m)
    have h : front (K := K) a (z - w) = 0 := by rw [map_sub, sub_eq_zero]; exact hm.symm
    exact ⟨_,⟨m,rfl⟩,z-w,⟨_,shift_skip h⟩,add_sub_cancel ..⟩
  · rintro ⟨_,⟨m,rfl⟩,_,⟨w,rfl⟩,rfl⟩
    exact ⟨m,by rw [map_add, front_shift, add_zero];rfl⟩

end Pencil

def linear (x : End K D) {r : ℕ} (hx : x^r = 0) : Pencil K D D where
  p := delta x
  t := x
  g := ev x r
  surj := fun z => ⟨_,ev_head hx z⟩
  exact := ev_ker hx
  ps := by intro f; rw [delta,LinearMap.sub_apply,LinearMap.sub_apply,lift_v,map_sub]
  gs := ev_shift hx

theorem linear_faithful (x : End K D) {r : ℕ} (hx : x^r = 0) (b : ℕ) :
    (linear x hx).Faithful LinearMap.id x r b :=
  fun _ => Iff.rfl

end TiedBlocks

end
end CommutingLifts
