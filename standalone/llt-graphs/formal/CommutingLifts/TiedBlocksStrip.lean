module
public import CommutingLifts.TiedBlocksRanks

/-!
# The rectangle and the actual coefficient strip detect a lattice residue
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

variable {W : Type*} [AddCommGroup W] [Module K W] {y : End K W} {r b l : ℕ}

theorem div_coeff (hy : y^r = 0) (f : ℕ → W) {i : ℕ} (hi : i < l) :
    divBy y r ((v (K := K)^l) f) i = (y^(l-1-i)) (ev y r f) := by
  have h : l = i+1+(l-1-i) := by omega
  rw [div_apply]
  conv => lhs; pattern (v (K := K)^l); rw [h]
  rw [pow_add, mul_apply_eq_comp, skip_shift, ev_pow hy]

theorem div_strip (hy : y^r = 0) (R z q : ℕ → W)
    (h : delta y R = (v (K := K)^l) q + lift (y^b) z) {i : ℕ} (hi : i < l) :
    R i = (y^(l-1-i)) (ev y r q) + (y^b) (divBy y r z i) := by
  have he : divBy y r (lift (y^b) z) = lift (y^b) (divBy y r z) := by
    ext j
    rw [lift_apply, div_apply, div_apply, ev_inter y (y^b) (commuteAt (Commute.pow_self y b))]
    rfl
  have hd := congrArg (divBy y r) h
  rw [div_delta hy, map_add, he] at hd
  rw [hd, Pi.add_apply, div_coeff hy q hi, lift_apply]

theorem strip_test (hy : y^r = 0) (R z q : ℕ → W) (hl : 0 < l)
    (h : delta y R = (v (K := K)^l) q + lift (y^b) z) :
    front (K := K) l (lift (range (y^b)).mkQ R) = 0 ↔ ev y r q ∈ range (y^b) := by
  simp only [front_zero, lift_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hh
    have h' := hh (l-1) (by omega)
    rw [div_strip hy R z q h (by omega : l-1 < l), Nat.sub_self, pow_zero, one_apply_eq_self] at h'
    exact ((range (y^b)).add_mem_iff_left ⟨_,rfl⟩).mp h'
  · intro hh i hi
    rw [div_strip hy R z q h hi]
    exact (range (y^b)).add_mem (imApply (Commute.pow_self y _) hh) ⟨_,rfl⟩

namespace Pencil

variable (L : Pencil K D G)

def Faithful (p : D →ₗ[K] W) (y : End K W) (r b : ℕ) : Prop :=
  ∀ q, ev y r (lift p q) ∈ range (y^b) ↔ q ∈ L.lat b

/-- Here f is the rectangle polynomial, R the unquotiented strip. -/
theorem bands (hy : y^r = 0) (p : D →ₗ[K] W) (hp : L.Faithful p y r b)
    (f : ℕ → D) (R z : ℕ → W)
    (h : delta y R = lift p f + lift (y^b) z)
    (hf : f ∈ L.lat b) :
    (front (K := K) l f = 0 ∧ front (K := K) l (lift (range (y^b)).mkQ R) = 0) ↔
    L.pack b l f = 0 := by
  rw [L.pack_zero]
  by_cases hl : l = 0
  · subst l
    exact iff_of_true ⟨front_zero.mpr (by omega),front_zero.mpr (by omega)⟩ ⟨f,hf,rfl⟩
  have H (q : ℕ → D) (hq : (v (K := K)^l) q = f) :
      front (K := K) l (lift (range (y^b)).mkQ R) = 0 ↔ q ∈ L.lat b := by
    rw [← hq, lift_pow] at h
    exact (strip_test hy R z (lift p q) (by omega) h).trans (hp q)
  constructor
  · rintro ⟨u,w⟩
    exact ⟨_,(H _ (shift_skip u)).mp w, shift_skip u⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨front_shift ..,(H q rfl).mpr hq⟩

end Pencil

end TiedBlocks

end
end CommutingLifts
