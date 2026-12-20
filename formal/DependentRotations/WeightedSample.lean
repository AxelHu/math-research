import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite word probabilities as weighted Hilbert norms. A frame is
the rotation accumulated before a specified cut of a word. -/

noncomputable section

namespace DependentRotations

open scoped InnerProductSpace

structure Mass (Ω : Type*) [Fintype Ω] where
  val : Ω → ℝ
  pos : ∀ ω, 0 < val ω
  one : ∑ ω, val ω = 1

abbrev Sample (Ω E : Type*) := PiLp 2 fun _ : Ω => E

namespace Mass

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : Mass Ω) (T : Ω → E ≃ₗᵢ[ℝ] E)

/-- Store an ordinary random vector in unweighted Hilbert coordinates. -/
def pack (f : Ω → E) : Sample Ω E :=
  WithLp.toLp 2 fun ω => Real.sqrt (p.val ω) • f ω

/-- Undo both the square-root weight and the frame. -/
def read (x : Sample Ω E) (ω : Ω) : E :=
  (T ω).symm ((Real.sqrt (p.val ω))⁻¹ • x.ofLp ω)

theorem pack_eval (f : Ω → E) (ω : Ω) :
    (p.pack f).ofLp ω = Real.sqrt (p.val ω) • f ω := rfl

theorem read_pack (f : Ω → E) (ω : Ω) :
    p.read T (p.pack f) ω = (T ω).symm (f ω) := by
  rw [read, pack_eval, inv_smul_smul₀ (Real.sqrt_pos.mpr (p.pos ω)).ne']

theorem restore (x : Sample Ω E) :
    p.pack (fun ω => T ω (p.read T x ω)) = x := by
  ext ω
  rw [pack_eval, read, LinearIsometryEquiv.apply_symm_apply,
    smul_inv_smul₀ (Real.sqrt_pos.mpr (p.pos ω)).ne']

@[simp] theorem read_zero (ω : Ω) : p.read T 0 ω = 0 := by
  simp [read, PiLp.zero_apply]

theorem read_add (x y : Sample Ω E) (ω : Ω) :
    p.read T (x + y) ω = p.read T x ω + p.read T y ω := by
  rw [read, PiLp.add_apply, smul_add, map_add]
  rfl

theorem read_sub (x y : Sample Ω E) (ω : Ω) :
    p.read T (x - y) ω = p.read T x ω - p.read T y ω := by
  rw [read, PiLp.sub_apply, smul_sub, map_sub]
  rfl

theorem read_smul (a : ℝ) (x : Sample Ω E) (ω : Ω) :
    p.read T (a • x) ω = a • p.read T x ω := by
  rw [read, PiLp.smul_apply, smul_comm, map_smul]
  rfl

theorem read_continuous (ω : Ω) : Continuous fun x => p.read T x ω :=
  (T ω).symm.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Ω => E) ω).const_smul _)

theorem inner_pack (f g : Ω → E) :
    inner ℝ (p.pack f) (p.pack g) = ∑ ω, p.val ω * inner ℝ (f ω) (g ω) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [pack_eval, pack_eval, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (p.pos ω).le]

theorem inner_read (x y : Sample Ω E) :
    inner ℝ x y = ∑ ω, p.val ω * inner ℝ (p.read T x ω) (p.read T y ω) := by
  calc
    _ = inner ℝ (p.pack fun ω => T ω (p.read T x ω))
        (p.pack fun ω => T ω (p.read T y ω)) := by rw [restore, restore]
    _ = _ := by simp only [inner_pack, LinearIsometryEquiv.inner_map_map]

theorem sq_read (x : Sample Ω E) :
    ‖x‖ ^ 2 = ∑ ω, p.val ω * ‖p.read T x ω‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, p.inner_read T]
  simp only [real_inner_self_eq_norm_sq]

theorem sq_pack (f : Ω → E) :
    ‖p.pack f‖ ^ 2 = ∑ ω, p.val ω * ‖f ω‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pack]
  simp only [real_inner_self_eq_norm_sq]

theorem const_sq (x : E) : ‖p.pack (fun _ => x)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [sq_pack, ← Finset.sum_mul, p.one, one_mul]

end Mass
end DependentRotations
