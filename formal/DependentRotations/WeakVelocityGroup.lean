import DependentRotations.WeakRealizeVelocity

/-!
# Products, moving conjugators and two independent scales
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {a b c g : ℕ → K} {s t : ℕ → ℝ}

theorem Small.commutator (ha : Small ρ a) (hb : Small ρ b) :
    Small ρ (fun i => ⁅a i,b i⁆) := ((ha.mul hb).mul ha.inv).mul hb.inv

theorem Velocity.mul (hx : Velocity ρ s a X) (hy : Velocity ρ s b Y) (hb : Small ρ b) :
    Velocity ρ s (fun i => a i * b i) (X + Y) := by
  have he (i) : (s i)⁻¹ • displacement ρ (a i*b i) =
      ((s i)⁻¹ • displacement ρ (a i))*rotationOp ρ (b i) +
        (s i)⁻¹ • displacement ρ (b i) := by
    simp only [displacement,rotationOp_mul,sub_mul,one_mul,smul_mul_assoc,← smul_add]
    abel_nf
  unfold Small at hb
  unfold Velocity at *
  simpa only [he,mul_one] using (hx.mul hb).add hy

theorem Velocity.conj (hx : Velocity ρ s a X) (hg : Small ρ g) :
    Velocity ρ s (fun i => g i*a i*(g i)⁻¹) X := by
  have hi := hg.inv
  unfold Small at hg hi
  unfold Velocity at *
  simpa only [displacement_conj,mul_smul_comm,smul_mul_assoc,mul_one,one_mul] using
    (hg.mul hx).mul hi

theorem scaled_commutator (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (a b : K) (s t : ℝ) :
    (s*t)⁻¹ • displacement ρ ⁅a,b⁆ =
    adj (s⁻¹ • displacement ρ a) (t⁻¹ • displacement ρ b) * rotationOp ρ (b*a)⁻¹ := by
  have he : displacement ρ ⁅a,b⁆ * rotationOp ρ (b*a) =
      adj (displacement ρ a) (displacement ρ b) := by
    have hh := displacement_commutator_identity ρ a b
    rw [adj_apply]
    rw [show displacement ρ (b*a) = rotationOp ρ (b*a) - 1 from rfl,
      mul_sub,mul_one,neg_sub] at hh
    exact (sub_right_inj.mp hh).symm
  simp only [map_smul,LinearMap.smul_apply,smul_smul,← he,smul_mul_assoc]
  rw [mul_assoc,← rotationOp_mul,mul_inv_cancel,rotationOp_one,mul_one,mul_inv_rev]

theorem Velocity.commutator (hx : Velocity ρ s a X) (hy : Velocity ρ t b Y)
    (ha : Small ρ a) (hb : Small ρ b) :
    Velocity ρ (fun i => s i*t i) (fun i => ⁅a i,b i⁆) (adj X Y) := by
  have hi := (hb.mul ha).inv
  unfold Small at hi
  unfold Velocity at *
  simpa only [scaled_commutator,adj_apply,mul_one] using
    ((hx.mul hy).sub (hy.mul hx)).mul hi

end DependentRotations.Mixing.Two
