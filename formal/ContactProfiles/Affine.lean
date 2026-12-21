import ContactProfiles.Limsup
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A specialization written entirely in affine coordinates. E can carry
any norm on the space of affine forms. Redundant parameters are harmless. -/

noncomputable section
open Set Filter Topology Asymptotics
open scoped ENNReal

namespace ContactProfiles

/-- A compact domain and a finite-dimensional parameter space E. The two
coefficient maps give the constant term and the slope of each parameter. -/
structure AffineData (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Set V
  compact : IsCompact D
  F : V → ℝ
  cont : ContinuousOn F D
  nonneg : ∀ x ∈ D, 0 ≤ F x
  r : V
  mem : r ∈ D
  zero : F r = 0
  unique : ∀ x ∈ D, F x = 0 → x = r
  b : E →L[ℝ] ℝ
  v : E →L[ℝ] V →L[ℝ] ℝ
  e : E
  b_one : b e = 1
  v_zero : v e = 0

namespace AffineData

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (M : AffineData V E)

def model : Section M.D E where
  F := fun x => M.F x
  A := fun x => M.b + M.v.flip x
  nonneg := fun x => M.nonneg x x.property
  continuous_F := continuousOn_iff_continuous_restrict.mp M.cont
  continuous_A := continuous_const.add (M.v.flip.continuous.comp continuous_subtype_val)

def anchor : M.model.Anchor where
  r := ⟨M.r, M.mem⟩
  zero := M.zero
  unique := fun x hx => Subtype.ext (M.unique _ x.property hx)
  e := M.e
  one := by
    intro x
    change M.b M.e + M.v M.e x = 1
    rw [M.b_one, M.v_zero]
    simp

/-- The radius is computed by testing the centered affine unit ball. -/
def displacements (β : ℝ) : Set ℝ :=
  {d | ∃ x ∈ M.D, M.F x ≤ β ∧ ∃ p : E, M.b p + M.v p M.r = 0 ∧
    ‖p‖ ≤ 1 ∧ -(M.v p (x - M.r)) = d}

def H (β : ℝ) : ℝ := sSup (M.displacements β)

/-- The literal profile using the ambient budget on both coefficients. -/
def omega (t : ℝ) : ℝ :=
  sSup (insert 0 {u | ∃ x ∈ M.D, ∃ p : E, ‖p‖ ≤ t ∧
    (∀ y ∈ M.D, 0 ≤ M.F y + M.b p + M.v p y) ∧
    M.F x + M.b p + M.v p x = 0 ∧ M.F x = u})

theorem eval_centered {p : E} (hp : M.b p + M.v p M.r = 0) (x : M.D) :
    M.model.A x p = M.v p (x.val - M.r) := by
  change M.b p + M.v p x = _
  rw [map_sub]
  linarith

theorem omega_eq : M.omega = M.model.omega := by
  funext t
  unfold omega Section.omega Section.profile
  apply congrArg sSup
  ext u
  constructor
  · rintro (rfl | ⟨x, hx, p, hp, hs, hz, rfl⟩)
    · exact Or.inl rfl
    refine Or.inr ⟨⟨x, hx⟩, mem_univ _, p, hp, ⟨?_, ?_⟩, rfl⟩
    · intro y
      change 0 ≤ M.F y + (M.b p + M.v p y)
      rw [← add_assoc]
      exact hs y y.property
    · change M.F x + (M.b p + M.v p x) = 0
      rwa [← add_assoc]
  · rintro (rfl | ⟨x, _, p, hp, ⟨hs, hz⟩, rfl⟩)
    · exact Or.inl rfl
    refine Or.inr ⟨x, x.property, p, hp, ?_, ?_, rfl⟩
    · intro y hy
      rw [add_assoc]
      exact hs ⟨y, hy⟩
    · rw [add_assoc]
      exact hz

theorem H_eq {β : ℝ} (hβ : 0 ≤ β) : M.H β = M.anchor.H β := by
  letI : CompactSpace M.D := isCompact_iff_compactSpace.mp M.compact
  have h0 : (0 : ℝ) ∈ M.displacements β := by
    refine ⟨M.r, M.mem, M.zero.le.trans hβ, 0, ?_, ?_, ?_⟩ <;> simp
  have hub : ∀ d ∈ M.displacements β, d ≤ M.anchor.H β := by
    rintro _ ⟨x, hx, hF, p, hp, hn, rfl⟩
    let z : M.D := ⟨x, hx⟩
    calc
      _ = -(M.model.A z p) := by rw [M.eval_centered hp]
      _ ≤ ‖M.model.A z p‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
      _ ≤ M.anchor.radius z * ‖p‖ := M.anchor.eval_le z p hp
      _ ≤ M.anchor.radius z := mul_le_of_le_one_right (M.anchor.radius_nonneg z) hn
      _ ≤ M.anchor.H β := M.anchor.radius_le_H hF
  have hb : BddAbove (M.displacements β) := ⟨_, fun _ h => hub _ h⟩
  refine le_antisymm (csSup_le ⟨0, h0⟩ hub) (M.anchor.H_le hβ ?_)
  intro x hx
  apply M.anchor.radius_le (le_csSup hb h0)
  intro p hp hn
  refine le_csSup hb ⟨x, x.property, hx, p, hp, hn.le, ?_⟩
  rw [M.eval_centered hp]

/-- The compact-section inequalities and all constants of Theorem 3.1. No
assumption is made about the existence or finiteness of either limit. -/
theorem sharp [FiniteDimensional ℝ E] {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    M.omega =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) ∧
    (ENNReal.ofReal γ * powerLimsup M.H γ) ^ (1 - γ)⁻¹ ≤
        powerLimsup M.omega (1 - γ)⁻¹ ∧
    powerLimsup M.omega (1 - γ)⁻¹ ≤ (powerLimsup M.H γ) ^ (1 - γ)⁻¹ := by
  letI : CompactSpace M.D := isCompact_iff_compactSpace.mp M.compact
  have hH : powerLimsup M.H γ = powerLimsup M.anchor.H γ := by
    apply limsup_congr
    filter_upwards [self_mem_nhdsWithin] with β hβ
    rw [M.H_eq (show 0 < β from hβ).le]
  rw [M.omega_eq, hH]
  exact ⟨M.model.omega_littleO, M.anchor.sharp_comparison hγ hγ'⟩

end AffineData
end ContactProfiles
