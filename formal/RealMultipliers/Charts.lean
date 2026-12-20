import RealMultipliers.Sections

/-! Local charts and relative closedness under the inverse linearizing coordinate. -/

noncomputable section
open Filter Set Topology Function

namespace RealMultipliers

/-- The inverse of the parametrization is given by a continuous left inverse
on the ambient neighborhood. This implies a homeomorphism onto the image. -/
def RegularCurve (Γ : Set ℂ) : Prop :=
  ∀ z ∈ Γ, ∃ (V : Set ℂ) (l r : ℝ) (γ : ℝ → ℂ) (ρ : ℂ → ℝ),
    IsOpen V ∧ z ∈ V ∧ l < r ∧ AnalyticOnNhd ℝ γ (Ioo l r) ∧
    (∀ t ∈ Ioo l r, deriv γ t ≠ 0) ∧
    γ '' Ioo l r = Γ ∩ V ∧ ContinuousOn ρ V ∧ LeftInvOn ρ γ (Ioo l r)

/-- A nonempty regular real-analytic curve, closed relative to the open domain. -/
def InvariantCurve (Ω : Set ℂ) (T : Set (ℂ → ℂ)) : Prop :=
  ∃ Γ : Set ℂ, Γ.Nonempty ∧ Γ ⊆ Ω ∧ IsOpen (Ω \ Γ) ∧ RegularCurve Γ ∧
    ∀ g ∈ T, MapsTo g Γ Γ

/-- The two holomorphic maps are inverses between their specified domains. -/
structure Chart (Ω U : Set ℂ) (h k : ℂ → ℂ) : Prop where
  source : IsOpen Ω
  target : IsOpen U
  forward : MapsTo h Ω U
  backward : MapsTo k U Ω
  left : LeftInvOn k h Ω
  right : LeftInvOn h k U
  hol : AnalyticOnNhd ℂ h Ω
  inv : AnalyticOnNhd ℂ k U

variable {Ω U : Set ℂ} {S : Set (ℂ → ℂ)} {h k : ℂ → ℂ} {d : ℂ}

theorem open_complement (hU : IsOpen U) (hd : d ≠ 0) :
    IsOpen (U \ (point d '' selected U S d)) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hn⟩
  by_cases h : (d * z).im = 0
  · have hcz : coord d z ∈ slice U d \ selected U S d := by
      exact ⟨show point d (coord d z) ∈ U by rwa [point_coord hd h],
        fun hc => hn ⟨coord d z, hc, point_coord hd h⟩⟩
    have hc := (continuous_coord d).continuousAt (x := z)
    filter_upwards [hU.eventually_mem hz, hc.preimage_mem_nhds
      ((open_omitted hU).mem_nhds hcz)] with w hw hcw
    refine ⟨hw, ?_⟩
    rintro ⟨t, ht, rfl⟩
    apply hcw.2
    rwa [coord_point hd]
  · have hc : ContinuousAt (fun w : ℂ => (d * w).im) z :=
      (Complex.continuous_im.comp (continuous_const.mul continuous_id)).continuousAt
    filter_upwards [hU.eventually_mem hz, hc.eventually_ne h] with w hw hw'
    refine ⟨hw, ?_⟩
    rintro ⟨t, _, rfl⟩
    exact hw' (by rw [point, mul_div_cancel₀ _ hd, Complex.ofReal_im])

namespace Chart
variable (C : Chart Ω U h k)
include C

theorem flip : Chart U Ω k h :=
  ⟨C.target, C.source, C.backward, C.forward, C.right, C.left, C.inv, C.hol⟩

theorem inverse_deriv {z : ℂ} (hz : z ∈ Ω) :
    deriv k (h z) * deriv h z = 1 := by
  have hd := (C.inv _ (C.forward hz)).differentiableAt.hasDerivAt.comp z
    (C.hol z hz).differentiableAt.hasDerivAt
  have he : id =ᶠ[𝓝 z] k ∘ h := (C.source.eventually_mem hz).mono fun _ ht => (C.left ht).symm
  exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_id z)

theorem nonzero {z : ℂ} (hz : z ∈ Ω) : deriv h z ≠ 0 := by
  have he := C.inverse_deriv hz
  intro hx
  rw [hx, mul_zero] at he
  exact zero_ne_one he

theorem regular (hd : d ≠ 0) (S : Set (ℂ → ℂ)) :
    RegularCurve (Ω ∩ h ⁻¹' (point d '' selected U S d)) := by
  rintro z ⟨hz, t, ht, he⟩
  obtain ⟨l, r, htr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((open_selected C.target).mem_nhds ht)
  let ρ := coord d ∘ h
  let V := Ω ∩ ρ ⁻¹' Ioo l r
  have hρ : ContinuousOn ρ Ω := (continuous_coord d).comp_continuousOn C.hol.continuousOn
  have maps : MapsTo (point d) (Ioo l r) U := fun _ hs => selected_subset (hsub hs)
  have inv : LeftInvOn ρ (k ∘ point d) (Ioo l r) := by
    intro s hs
    exact (congrArg (coord d) (C.right (maps hs))).trans (coord_point hd s)
  refine ⟨V, l, r, k ∘ point d, ρ, hρ.isOpen_inter_preimage C.source isOpen_Ioo,
    ⟨hz, ?_⟩, htr.1.trans htr.2, ?_, ?_, ?_, hρ.mono inter_subset_left, inv⟩
  · change coord d (h z) ∈ Ioo l r
    rwa [← he, coord_point hd]
  · exact fun s hs => (analytic_real (C.inv _ (maps hs))).comp (analytic_point d s)
  · intro s hs
    have he' := ((C.inv _ (maps hs)).differentiableAt.hasDerivAt.comp s
      (deriv_point d s)).deriv
    rw [he']
    exact mul_ne_zero (C.flip.nonzero (maps hs)) (one_div_ne_zero hd)
  · apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have hks := C.backward (maps hs)
      exact ⟨⟨hks, s, hsub hs, (C.right (maps hs)).symm⟩, hks,
        show ρ ((k ∘ point d) s) ∈ Ioo l r by rwa [inv hs]⟩
    · rintro y ⟨⟨hy, s, _, hsy⟩, _, hρy⟩
      change coord d (h y) ∈ Ioo l r at hρy
      rw [← hsy, coord_point hd] at hρy
      exact ⟨s, hρy, (congrArg k hsy).trans (C.left hy)⟩

theorem relatively_closed (hd : d ≠ 0) (S : Set (ℂ → ℂ)) :
    IsOpen (Ω \ (Ω ∩ h ⁻¹' (point d '' selected U S d))) := by
  have he : Ω \ (Ω ∩ h ⁻¹' (point d '' selected U S d)) =
      Ω ∩ h ⁻¹' (U \ point d '' selected U S d) := by
    ext z
    exact ⟨fun hz => ⟨hz.1, C.forward hz.1, fun hp => hz.2 ⟨hz.1, hp⟩⟩,
      fun hz => ⟨hz.1, fun hp => hz.2.2 hp.2⟩⟩
  rw [he]
  exact C.hol.continuousOn.isOpen_inter_preimage C.source (open_complement C.target hd)

end Chart
end RealMultipliers
