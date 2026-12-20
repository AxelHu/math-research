import LatticeStationarity.Rational

/-! The bases and digits here are arbitrary complex numbers. No
hypothesis is placed on the arithmetic of the translations. -/

noncomputable section

namespace LatticeStationarity

open Finset Polynomial RatFunc NumberField

theorem rational_gap (K : Type*) [Field K] :
    GapProperty (RatFunc.X : RatFunc K) (fun A _ => A) := by
  classical
  intro S
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors K[X]) S
  let d := algebraMap K[X] (RatFunc K) b
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero b.property)
  let U := S.image (fun s => d*s)
  have hu : ∀ s ∈ U, IsLocalization.IsInteger K[X] s := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    simpa only [d, Algebra.smul_def] using hb t ht
  obtain ⟨D,hD⟩ := (U.finite_toSet.image (fun s => s.intDegree.toNat)).bddAbove
  refine ⟨(D : ℝ)+1, by positivity, ?_⟩
  intro n g z hg h
  by_contra hz
  have h' := h.scale d
  have hlo := degree_suffix hu h' (mul_ne_zero hd hz)
  obtain ⟨a,ha,he⟩ := h'.left
  rw [he] at hlo
  have hhi (i) (hi : i < n) : (a i).intDegree ≤ D :=
    Int.toNat_le.mp (hD ⟨a i, ha i hi, rfl⟩)
  have hh : g ≤ D := by exact_mod_cast hlo.trans (degree_prefix D hhi)
  exact hg.not_ge ((Nat.cast_le.mpr hh).trans (le_add_of_nonneg_right zero_le_one))

theorem transcendental_gap {β : ℂ} (hb : Transcendental ℚ β) :
    GapProperty β (fun A _ => A) := by
  let φ := (aeval (R := ℚ) β).toRingHom
  have hφ : nonZeroDivisors ℚ[X] ≤ (nonZeroDivisors ℂ).comap φ := by
    intro p hp
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
      hb ⟨p, nonZeroDivisors.ne_zero hp, h⟩
  have h := (rational_gap ℚ).map (RatFunc.liftRingHom φ hφ)
  rw [RatFunc.liftRingHom_X] at h
  have he : φ Polynomial.X = β := aeval_X β
  rwa [he] at h

theorem algebraic_gap {β : ℂ} (hb : IsAlgebraic ℚ β) (hn : β ≠ 0)
    (hc : ‖β‖ < 1) : GapProperty β (fun A n => A * logarithmic n) := by
  let E := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hb.isIntegral
  letI : NumberField E := NumberField.of_module_finite ℚ E
  let b : E := ⟨β,IntermediateField.mem_adjoin_simple_self ℚ β⟩
  let φ := E.val.toRingHom
  have h : b ≠ 0 := fun he => hn (by change φ b = 0; rw [he,map_zero])
  have hw : InfinitePlace.mk φ b < 1 := hc
  have hg := separated h _ hw
  exact hg.map φ

theorem complex_gap {β : ℂ} (hn : β ≠ 0) (hc : ‖β‖ < 1) :
    GapProperty β (fun A n => A * logarithmic n) := by
  by_cases hb : IsAlgebraic ℚ β
  · exact algebraic_gap hb hn hc
  intro S
  obtain ⟨A,hA,h⟩ := transcendental_gap hb S
  refine ⟨A,hA,?_⟩
  intro n g z hg
  have he : A ≤ A * logarithmic n := le_mul_of_one_le_right hA.le (logarithmic_one _)
  exact h n g z (he.trans_lt hg)

end LatticeStationarity
