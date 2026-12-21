import GaussianPins.OnePin.Orbit

/-! Dichotomy for the lengths of an arbitrary homogeneous dense-rotation
attractor. No separation, lattice, or dimension assumptions are needed. -/
noncomputable section
namespace OnePin
open MeasureTheory Measure GaussianPins Metric Set
open scoped ENNReal

def FullLength (A : Set ℂ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ v : Circle, c≤volume.real (shadow A v)

lemma finite_length {A : Set ℂ} (hc : IsCompact A) (v : Circle) :
    volume (shadow A v)≠⊤ :=
  (hc.image (continuous_project v)).measure_lt_top.ne

lemma length_patch {A : Set ℂ} (hc : IsCompact A) (hp : ¬(zeroSet A).Nonempty) :
    ∃ (c : ℝ) (V : Set Circle), IsOpen V ∧ V.Nonempty ∧ 0<c ∧ ∀ v∈V,
      c≤volume.real (shadow A v) := by
  let U (n : ℕ) := {v | volume (shadow A v)<(n:ℝ≥0∞)⁻¹}
  have he : ¬(⋂ n, U n).Nonempty := by
    rintro ⟨v,hv⟩
    have h : volume (shadow A v)≠0 := fun h => hp ⟨v,h⟩
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt h
    exact hn.not_ge (show volume (shadow A v)<(n:ℝ≥0∞)⁻¹ from mem_iInter.mp hv n).le
  obtain ⟨n,V,ho,hv,h⟩ := open_patch (U:=U) (fun _ => length_open hc _) he
  have hb (v) (hm : v∈V) : (n:ℝ≥0∞)⁻¹≤volume (shadow A v) := le_of_not_gt (h v hm)
  obtain ⟨v,hm⟩ := hv
  have ht := (hb v hm).trans_lt (lt_top_iff_ne_top.mpr (finite_length hc v))
  exact ⟨_,V,ho,⟨v,hm⟩,ENNReal.toReal_pos
    (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)).ne' ht.ne,
    fun w hw => ENNReal.toReal_mono (finite_length hc w) (hb w hw)⟩

variable {m : ℕ} [NeZero m] (S : System m)

lemma lower_length (v : Circle) (a : ℝ)
    (ha : a≤volume.real (shadow S.attractor (v*S.unit⁻¹))) :
    S.N⁻¹*a≤volume.real (shadow S.attractor v) := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_length S.compact v)) (length_step S v)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal S.pos.le] at h
  exact (inv_mul_le_iff₀ S.pos).mpr (ha.trans h)

theorem length_dichotomy (hu : Rotates S.unit⁻¹) :
    (IsGδ (zeroSet S.attractor) ∧ Dense (zeroSet S.attractor)) ∨ FullLength S.attractor := by
  by_cases h : (zeroSet S.attractor).Nonempty
  · exact .inl ⟨zero_gdelta S.compact,dense_step hu (fun _ => zero_step S) h⟩
  obtain ⟨c,V,ho,hv,hc,hp⟩ := length_patch S.compact h
  exact .inr (propagate (F:=fun v b => b≤volume.real (shadow S.attractor v))
    hu (inv_pos.mpr S.pos) S.small.le (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (lower_length S) ho hv hc hp)

lemma FullLength.positive {A : Set ℂ} (h : FullLength A) (v : Circle) :
    0<volume (shadow A v) := by
  obtain ⟨c,hc,hl⟩ := h
  exact pos_of_ne_zero fun he => by
    have hz := hc.trans_le (hl v)
    rw [measureReal_def,he,ENNReal.toReal_zero] at hz
    exact lt_irrefl _ hz

end OnePin
