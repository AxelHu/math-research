import GaussianPins.ExactPins
import Mathlib.MeasureTheory.Measure.Regular

/-! The zero length locus of a compact projection family is Gδ.
A single branch of a homogeneous system propagates zero length. -/
noncomputable section
namespace OnePin
open MeasureTheory Measure GaussianPins Complex Metric Set
open scoped ENNReal

def shadow (A : Set ℂ) (v : Circle) := project v '' A

def zeroSet (A : Set ℂ) := {v : Circle | volume (shadow A v)=0}

lemma joint : Continuous (fun z : Circle × ℂ => project z.1 z.2) :=
  Complex.continuous_re.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)

lemma shadow_open {A : Set ℂ} (hc : IsCompact A) {U : Set ℝ} (hu : IsOpen U) :
    IsOpen {v : Circle | shadow A v ⊆ U} := by
  refine isOpen_iff_forall_mem_open.mpr fun v hv => ?_
  let F := fun z : Circle × ℂ => project z.1 z.2
  have h : ({v} : Set Circle) ×ˢ A ⊆ F ⁻¹' U := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    change w=v at hw
    subst w
    exact hv ⟨z,hz,rfl⟩
  obtain ⟨V,W,hV,_,hv',hw,hvw⟩ :=
    generalized_tube_lemma isCompact_singleton hc (hu.preimage joint) h
  refine ⟨V,?_,hV,hv' (mem_singleton v)⟩
  intro w hx
  rintro _ ⟨z,hz,rfl⟩
  exact hvw (show (w,z)∈V ×ˢ W from ⟨hx,hw hz⟩)

lemma length_open {A : Set ℂ} (hc : IsCompact A) (r : ℝ≥0∞) :
    IsOpen {v : Circle | volume (shadow A v)<r} := by
  refine isOpen_iff_forall_mem_open.mpr fun v hv => ?_
  obtain ⟨U,hu,ho,hm⟩ := (shadow A v).exists_isOpen_lt_of_lt r hv
  exact ⟨_,fun _ hw => (measure_mono hw).trans_lt hm,shadow_open hc ho,hu⟩

theorem zero_gdelta {A : Set ℂ} (hc : IsCompact A) : IsGδ (zeroSet A) := by
  refine isGδ_iff_eq_iInter_nat.mpr
    ⟨fun n => {v | volume (shadow A v)<(n:ℝ≥0∞)⁻¹},fun _ => length_open hc _,?_⟩
  ext v
  rw [mem_iInter]
  change volume (shadow A v)=0 ↔ ∀ n : ℕ, volume (shadow A v)<(n:ℝ≥0∞)⁻¹
  constructor
  · intro h n
    rw [h]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · intro h
    by_contra ha
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt ha
    exact (h n).not_ge hn.le

variable {m : ℕ} [NeZero m] (S : System m)

omit [NeZero m] in
lemma one_branch (v : Circle) (a : Fin m) :
    ∀ x∈shadow S.attractor (v*S.unit⁻¹),
    S.N⁻¹*x+project v (S.digit a)∈shadow S.attractor v := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨S.step a z,?_,?_⟩
  · rw [S.self_similar]
    exact mem_iUnion.mpr ⟨a,z,hz,rfl⟩
  rw [S.step_re,add_comm]

lemma length_step (v : Circle) :
    volume (shadow S.attractor (v*S.unit⁻¹))≤
      ENNReal.ofReal S.N*volume (shadow S.attractor v) := by
  let V := (fun x => x+project v (S.digit 0)) ⁻¹' shadow S.attractor v
  have h : shadow S.attractor (v*S.unit⁻¹) ⊆ (fun x => S.N⁻¹*x) ⁻¹' V :=
    fun x hx => one_branch S v 0 x hx
  refine (measure_mono h).trans_eq ?_
  rw [Real.volume_preimage_mul_left (inv_ne_zero S.pos.ne'),inv_inv,abs_of_pos S.pos]
  unfold V
  rw [measure_preimage_add_right]

lemma zero_step {v : Circle} (hv : v∈zeroSet S.attractor) :
    v*S.unit⁻¹∈zeroSet S.attractor := by
  change volume (shadow S.attractor v)=0 at hv
  exact nonpos_iff_eq_zero.mp ((length_step S v).trans_eq (by rw [hv,mul_zero]))

end OnePin
