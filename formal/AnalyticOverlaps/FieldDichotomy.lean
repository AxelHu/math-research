import AnalyticOverlaps.FieldRatio

/-!
# Polynomial fields or projective branches

This is the field dichotomy in a coordinate in which one branch is a
real linear contraction. The algebra is allowed to be any closed real
Lie algebra preserved by the pullbacks, and need not be minimal.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Topology

def pullback (F W : ℂ → ℂ) (z : ℂ) : ℂ := W (F z) * (deriv F z)⁻¹

def Preserves (G : Space) (F : ℂ → ℂ) : Prop :=
  ∀ ⦃W : ℂ → ℂ⦄, W ∈ G → pullback F W ∈ G

variable {Ω : Set ℂ} {G : Space} {a : ℝ} {F : ℂ → ℂ}

lemma Preserves.dilation (h : Preserves G F) (hc : CompactClosed Ω G)
    (ho : IsOpen Ω) (ha : a ≠ 0) (hlt : ‖a‖ < 1)
    (hlin : EqOn F (fun z => (a : ℂ) * z) Ω) : Dilation G a := by
  refine ⟨ha, hlt, ?_⟩
  intro W hW
  apply hc.congr (G.smul_mem a (h hW))
  intro z hz
  have hd : deriv F z = (a : ℂ) := by
    simpa using (((hasDerivAt_id' z).const_mul (a : ℂ)).congr_of_eventuallyEq
      (hlin.eventuallyEq_of_mem (ho.mem_nhds hz))).deriv
  erw [Pi.smul_apply, Complex.real_smul, pullback, hd, hlin hz, mul_comm,
    mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha), mul_one]

lemma Preserves.inverseDerivative_mem (h : Preserves G F) (L : LieClosed G) :
    inverseDerivative F ∈ G := by
  convert h L.one using 1
  funext z
  simp [pullback, inverseDerivative, power]

lemma Preserves.first_mem (h : Preserves G F) (L : LieClosed G)
    (hr : (F 0).im = 0) (hx : power 1 ∈ G) : first F ∈ G := by
  have hv := G.sub_mem (h hx) (G.smul_mem (F 0).re (h.inverseDerivative_mem L))
  have hr0 : ((F 0).re : ℂ) = F 0 := by simp [Complex.ext_iff, hr]
  convert hv using 1
  funext z
  erw [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, hr0]
  simp [first, pullback, power, inverseDerivative, sub_mul]

lemma Preserves.second_mem (h : Preserves G F) (L : LieClosed G)
    (hr : (F 0).im = 0) (hx : power 2 ∈ G) : second F ∈ G := by
  have h1 := L.lower_power hx
  have hv := G.sub_mem
    (G.sub_mem (h hx) (G.smul_mem (F 0).re (h h1)))
    (G.smul_mem (F 0).re (h.first_mem L hr h1))
  have hr0 : ((F 0).re : ℂ) = F 0 := by simp [Complex.ext_iff, hr]
  convert hv using 1
  funext z
  erw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul, hr0]
  simp only [second, first, pullback, power, inverseDerivative]
  ring

theorem HolomorphicLie.projective_of_not_all (L : HolomorphicLie Ω G)
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω) (h0 : 0 ∈ Ω)
    (ha : Dilation G a) (hnf : ¬ AllPolynomials G)
    (hF : RegularOn Ω F) (hp : Preserves G F) : ProjectiveOn Ω F := by
  have hA := hp.inverseDerivative_mem L.toLieClosed
  by_cases h1 : power 1 ∈ G
  · have hB := hp.first_mem L.toLieClosed hF.realZero h1
    by_cases h2 : power 2 ∈ G
    · have hC := hp.second_mem L.toLieClosed hF.realZero h2
      exact hF.projective_of_quadratics ho h0 (L.quadratic ha h0 hΩ hnf hB)
        (L.quadratic ha h0 hΩ hnf hC)
    · exact hF.projective_of_affines ho h0 (L.affine ha h0 hΩ h2 hA)
        (L.affine ha h0 hΩ h2 hB)
  · exact hF.projective_of_constant ho hΩ h0 (L.constant ha h0 hΩ h1 hA)

/-- The family can have arbitrary cardinality. Real coefficients are
obtained from the traces of the fields and the images of the origin. -/
theorem dichotomy {ι : Type*} (φ : ι → ℂ → ℂ)
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω) (h0 : 0 ∈ Ω)
    (L : HolomorphicLie Ω G) (hφ : ∀ i, RegularOn Ω (φ i))
    (hp : ∀ i, Preserves G (φ i))
    (i₀ : ι) (ha : a ≠ 0) (hlt : ‖a‖ < 1)
    (hlin : EqOn (φ i₀) (fun z => (a : ℂ) * z) Ω) :
    AllPolynomials G ∨ ∀ i, ProjectiveOn Ω (φ i) := by
  have hs := (hp i₀).dilation L.closed ho ha hlt hlin
  by_cases h : AllPolynomials G
  · exact Or.inl h
  · exact Or.inr fun i => L.projective_of_not_all ho hΩ h0 hs h (hφ i) (hp i)

end AnalyticOverlaps.Field
