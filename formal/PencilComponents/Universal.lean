import PencilComponents.Eval

/-! A universal mapping property for the eight-dimensional algebra.
No choice of a normal form for polynomial representatives is required. -/
namespace PencilComponents.Cubic.Relations
open Model
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
variable {a b c d : R} (h : Relations a b c d)

include h in
set_option maxHeartbeats 1000000 in
theorem eval_mul (v w : Model K) :
    eval a b c d (v*w) = eval a b c d v * eval a b c d w := by
  have shift (x : K) (z : R) :
      eval a b c d v * (algebraMap K R x * z) =
        algebraMap K R x * (eval a b c d v * z) := mul_left_comm _ _ _
  conv_rhs =>
    rhs
    unfold eval
  simp only [Function.comp_apply, mul_add, shift]
  rw [h.mult_a, h.mult_b, h.mult_c, h.mult_d, h.mult_ac, h.mult_ad, h.mult_bd]
  rw [mult]
  have two : algebraMap K R 2 = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  simp [eval, times, coord, two]
  ring

def lift (K : Type*) [CommRing K] [Algebra K R] (h : Relations a b c d) :
    Model K →ₐ[K] R where
  toFun := eval a b c d
  map_zero' := by simp [eval]
  map_one' := by simp [eval]
  map_add' v w := by
    simp [eval]
    ring
  map_mul' := h.eval_mul
  commutes' r := by simp [eval, scalar, coord]

include h in
theorem lift_generators (K : Type*) [CommRing K] [Algebra K R] :
    h.lift K (A K) = a ∧ h.lift K (B K) = b ∧
      h.lift K (C K) = c ∧ h.lift K (D K) = d := by
  simp [lift, eval, A, B, C, D, coord]

theorem determined (φ ψ : Model K →ₐ[K] R) (ha : φ (A K) = ψ (A K))
    (hb : φ (B K) = ψ (B K)) (hc : φ (C K) = ψ (C K))
    (hd : φ (D K) = ψ (D K)) : φ = ψ := by
  apply AlgHom.ext
  intro v
  rw [expand v]
  simp only [map_add, map_smul, map_one, map_mul, ha, hb, hc, hd]

include h in
theorem universal (K : Type*) [CommRing K] [Algebra K R] :
    ∃! φ : Model K →ₐ[K] R,
      φ (A K) = a ∧ φ (B K) = b ∧ φ (C K) = c ∧ φ (D K) = d := by
  have g := h.lift_generators K
  refine ⟨h.lift K, g, ?_⟩
  rintro φ ⟨ha, hb, hc, hd⟩
  exact determined _ _ (ha.trans g.1.symm) (hb.trans g.2.1.symm)
    (hc.trans g.2.2.1.symm) (hd.trans g.2.2.2.symm)

end PencilComponents.Cubic.Relations
