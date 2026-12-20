import DependentRotations.WeightedSample

/-! Past, rotated future and rotated constants. Encoding by the same
square-root weights at every cut allows direct subspace comparisons. -/

noncomputable section
namespace DependentRotations.Mass

open scoped InnerProductSpace
open Submodule

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : Mass Ω) (T : Ω → E ≃ₗᵢ[ℝ] E)

def constrained (a b : Ω → Ω → Ω) : Submodule ℝ (Sample Ω E) where
  carrier := {x | ∀ w v, p.read T x (a w v) = p.read T x (b w v)}
  zero_mem' := fun _ _ => by simp
  add_mem' := by
    intro x y hx hy w v
    rw [read_add, read_add, hx w v, hy w v]
  smul_mem' := by
    intro r x hx w v
    rw [read_smul, read_smul, hx w v]

theorem constrained_closed (a b : Ω → Ω → Ω) :
    IsClosed (p.constrained T a b : Set (Sample Ω E)) := by
  have h : (p.constrained T a b : Set (Sample Ω E)) =
      ⋂ w, ⋂ v, {x | p.read T x (a w v) = p.read T x (b w v)} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [h]
  exact isClosed_iInter fun w => isClosed_iInter fun v =>
    isClosed_eq (p.read_continuous T (a w v)) (p.read_continuous T (b w v))

instance constrained_project [CompleteSpace E] (a b : Ω → Ω → Ω) :
    (p.constrained T a b).HasOrthogonalProjection := by
  letI : IsClosed (p.constrained T a b : Set (Sample Ω E)) := p.constrained_closed T a b
  haveI : CompleteSpace ↥(p.constrained T a b) :=
    IsClosed.completeSpace_coe (s := (p.constrained T a b : Set (Sample Ω E)))
  exact HasOrthogonalProjection.ofCompleteSpace _

variable (s : Ω → Ω → Ω)

abbrev past := p.constrained T s (fun w _ => w)
abbrev future := p.constrained T s (fun _ v => v)
abbrev common := p.constrained T (fun w _ => w) (fun _ v => v)

theorem common_le_past : p.common T ≤ p.past T s :=
  fun _ hx w v => hx (s w v) w

theorem common_le_future : p.common T ≤ p.future T s :=
  fun _ hx w v => hx (s w v) v

theorem common_eq : p.common T = p.past T s ⊓ p.future T s := by
  refine le_antisymm (le_inf (common_le_past _ _ _) (common_le_future _ _ _)) ?_
  intro x hx w v
  exact (hx.1 w v).symm.trans (hx.2 w v)

/-- The isometric copy of an ordinary vector in the common space. -/
def lift (z : E) := p.pack fun ω => T ω z

@[simp] theorem read_lift (z : E) (ω : Ω) : p.read T (p.lift T z) ω = z := by
  rw [lift, read_pack, LinearIsometryEquiv.symm_apply_apply]

theorem lift_mem (z : E) : p.lift T z ∈ p.common T := by
  intro w v
  rw [read_lift, read_lift]

theorem lift_onto (x : Sample Ω E) (hx : x ∈ p.common T) : ∃ z, p.lift T z = x := by
  haveI : Nonempty Ω := by
    by_contra! he
    have h := p.one
    simp at h
  obtain ⟨v⟩ : Nonempty Ω := inferInstance
  refine ⟨p.read T x v, ?_⟩
  calc
    _ = p.pack (fun ω => T ω (p.read T x ω)) := by
      unfold lift
      congr 1
      funext ω
      rw [hx v ω]
    _ = x := p.restore T x

def avg (x : Sample Ω E) : E :=
  ∑ ω, p.val ω • p.read T x ω

theorem inner_lift (z : E) (x : Sample Ω E) :
    inner ℝ (p.lift T z) x = inner ℝ z (p.avg T x) := by
  rw [p.inner_read T, avg, inner_sum]
  simp only [real_inner_smul_right, read_lift]

theorem avg_lift (z : E) : p.avg T (p.lift T z) = z := by
  unfold avg
  simp only [read_lift, ← Finset.sum_smul, p.one, one_smul]

theorem centered {x : Sample Ω E} (hx : x ∈ (p.common T)ᗮ) :
    p.avg T x = 0 := by
  have h := ((p.common T).mem_orthogonal x).mp hx _ (p.lift_mem T (p.avg T x))
  rw [inner_lift, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem common_projection [CompleteSpace E] (x : Sample Ω E) :
    (p.common T).starProjection x = p.lift T (p.avg T x) := by
  have h : x - p.lift T (p.avg T x) ∈ (p.common T)ᗮ := by
    refine ((p.common T).mem_orthogonal _).mpr ?_
    intro y hy
    obtain ⟨z, rfl⟩ := p.lift_onto T y hy
    rw [inner_sub_right, inner_lift, inner_lift, avg_lift, sub_self]
  rw [← starProjection_apply_eq_zero_iff] at h
  rw [map_sub, starProjection_eq_self_iff.mpr (p.lift_mem T _), sub_eq_zero] at h
  exact h

end DependentRotations.Mass
