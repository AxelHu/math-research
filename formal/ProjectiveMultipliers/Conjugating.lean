import ProjectiveMultipliers.Commutator
import ProjectiveMultipliers.Eigenbasis
import Mathlib.Tactic.Group

/-! The original loxodromic pair already suffices for the fixed-length
table. Construct a pair in the length kernel and transport the tests
back to the original coordinates. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix Filter
open scoped ComplexConjugate

theorem balanced_normal {L : Layers Lift} {g x : Lift}
    (hg : g ∈ underlying L) (hx : x ∈ balanced L) : g*x*g⁻¹ ∈ balanced L := by
  obtain ⟨d,e,hd⟩ := hg
  obtain ⟨k,hk⟩ := hx
  have h := (hd.mul hk).mul hd.inv
  rw [show e+k+d=d+k+e by omega] at h
  exact ⟨_,h⟩

private def axis (j : Fin 2) : Vec := fun i => if i = j then 1 else 0

private theorem axis_ne (j : Fin 2) : axis j ≠ 0 := by
  intro h
  have he := congrFun h j
  simp [axis] at he

private theorem axis_entry (X : Lift) (i j : Fin 2) :
    (mat X *ᵥ axis j) i = mat X i j := by
  simp [Matrix.mulVec, dotProduct, axis]

/-- Find a matrix with four nonzero entries after a prescribed basis change. -/
theorem full_after_conjugation {H : Subgroup Lift} (D : Data H) (P : Lift) :
    ∃ g ∈ H, ∀ i j, mat (P⁻¹*g*P) i j ≠ 0 := by
  let u : Entry → Vec := fun p => mat P *ᵥ axis p.1
  let v : Entry → Vec := fun p => axis p.2
  obtain ⟨g,hg,hi⟩ := avoid_finite D P⁻¹ u v (fun p => image_ne P (axis_ne p.1))
    (fun p => axis_ne p.2)
  refine ⟨g,hg,?_⟩
  have h (i j : Fin 2) : wedge (mat (P⁻¹*g*P) *ᵥ axis j) (axis i) ≠ 0 := by
    simpa only [u,v,mat,Matrix.mulVec_mulVec,SpecialLinearGroup.coe_mul] using hi (j,i)
  refine Fin.forall_fin_two.mpr ⟨fun j => ?_,fun j => ?_⟩
  · have hj := h 1 j
    simp only [wedge, axis_entry] at hj
    simpa [axis] using hj
  · have hj := h 0 j
    simp only [wedge, axis_entry] at hj
    simpa [axis] using hj

/-- A sufficiently large power conjugated by a mixing matrix has no
zero entries. This stays inside every normal subgroup containing Z. -/
theorem full_power {Z B : Lift} {z : ℂ} (hz : 1 < ‖z‖)
    (hZ : mat Z = diagonal ![z,z⁻¹]) (hB : ∀ i j, mat B i j ≠ 0) :
    ∃ n : ℕ, ∀ i j, mat (B*Z^n*B⁻¹) i j ≠ 0 := by
  apply Eventually.exists (f := atTop)
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let a := mat B i 0 * mat B⁻¹ 0 j
  let b := mat B i 1 * mat B⁻¹ 1 j
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    have h := vec_ne (image_ne B⁻¹ (axis_ne j))
    rw [axis_entry, axis_entry] at h
    exact h.imp (mul_ne_zero (hB i 0)) (mul_ne_zero (hB i 1))
  have he (n : ℕ) : mat (B*Z^n*B⁻¹) i j = a*z^n + b*z⁻¹^n := by
    have hm : mat (B*Z^n*B⁻¹) = (mat B * mat Z ^ n) * mat B⁻¹ := by
      simp only [mat, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow]
    rw [hm, hZ, Matrix.diagonal_pow, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp only [a,b,Pi.pow_apply,cons_val_zero,cons_val_one]
    ring
  simp only [he]
  exact eventually_nonzero hz hab

/-- Record the subgroup in new determinant-one coordinates. -/
def inBasis (H : Subgroup Lift) (P : Lift) : Subgroup Lift :=
  H.comap (MulAut.conj P).toMonoidHom

private theorem inBasis_mem {H : Subgroup Lift} (P : Lift) {g : Lift} (hg : g ∈ H) :
    P⁻¹*g*P ∈ inBasis H P := by
  change P * (P⁻¹*g*P) * P⁻¹ ∈ H
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hg

theorem balanced_data (L : Layers Lift) (D : Data (underlying L)) :
    ∃ P : Lift, Nonempty (Data (inBasis (balanced L) P)) := by
  obtain ⟨j,_,_,hc,hr⟩ := four_commutators L D
  let C := D.Z^j*D.W*(D.Z^j)⁻¹*D.W⁻¹
  obtain ⟨P,z,hz,hrot,hdiag⟩ := eigenbasis C hr
  obtain ⟨g,hg,hfull⟩ := full_after_conjugation D P
  let Z := P⁻¹*C*P
  let B := P⁻¹*g*P
  obtain ⟨n,hn⟩ := full_power hz hdiag hfull
  have hBn : B*Z^n*B⁻¹ ∈ inBasis (balanced L) P := by
    have hp : Z^n = P⁻¹*C^n*P := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        unfold Z
        group
    rw [hp]
    have he : B*(P⁻¹*C^n*P)*B⁻¹ = P⁻¹*(g*C^n*g⁻¹)*P := by unfold B; group
    rw [he]
    exact inBasis_mem P (balanced_normal hg ((balanced L).pow_mem hc n))
  exact ⟨P,⟨⟨Z,B*Z^n*B⁻¹,z,inBasis_mem P hc,hBn,hdiag,hn,hz,hrot⟩⟩⟩

theorem probe_in_basis {H : Subgroup Lift} {P : Lift} (D : Data (inBasis H P))
    (X : Lift) {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g ∈ H, probe X v w g ≠ 0 := by
  obtain ⟨g,hg,h⟩ := group_probe D (P⁻¹*X*P) (image_ne P⁻¹ hv) (image_ne P⁻¹ hw)
  refine ⟨P*g*P⁻¹,hg,?_⟩
  rw [probe, ← mul_assoc X (P*g) P⁻¹, cyclic_moves _ P⁻¹ v, cyclic_moves _ P⁻¹ w,
    cyclic_trace _ P⁻¹]
  simpa only [probe, mul_assoc] using h

/-- Exact-length tables require a loxodromic pair in the original generated
group only. No such pair in its length-zero subgroup is assumed. -/
theorem prescribed_length (L : Layers Lift) (D : Data (underlying L)) :
    ∃ N, ∀ n ≥ N, ∃ T : Set Lift, T ⊆ L.level n ∧ T.Finite ∧ T.ncard ≤ 135 ∧
      ∀ X Y : Lift, distinct X Y → ∃ t ∈ T,
        traceSq (X*t) ≠ conj (traceSq (X*t)) ∧ noCommonLine (X*t) (Y*t) := by
  obtain ⟨P,⟨D'⟩⟩ := balanced_data L D
  exact exact_length_of_probe L (fun X _ _ => probe_in_basis D' X)

end ProjectiveMultipliers
