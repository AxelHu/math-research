import ObservedBands.Visible.Weighted

/-! The set of possible exceptional centres is independent of the
amplitude. The expanded cover still has radius one. -/

noncomputable section
namespace Visible
open MeasureTheory Real Finset Set PeakFlat.ActualFourierLaw

variable {V ι J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype J]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace V] [BorelSpace V]
  {N : ℕ} {τ Q L B T S R : ℝ} {K : Set V}

def Covered (F : Finset V) (x : V) := ∃ y∈F, dist x y≤1

omit [BorelSpace V] in
theorem shift_cover (ν : Measure V) (F : Finset V)
    (hF : ∀ x : V, ‖x‖≤T → B<‖fourier ν x‖ → Covered F x)
    (v : J → V) (hv : ∀ j, ‖v j‖≤R) (ht : S+2*R≤T) :
    ∃ G : Finset V, G.card≤F.card * Fintype.card J * Fintype.card J ∧
      ∀ ξ : V, ‖ξ‖≤S → ¬Covered G ξ → ∀ i j, ‖fourier ν (ξ+v i-v j)‖≤B := by
  classical
  let H := (F ×ˢ (univ : Finset J)) ×ˢ (univ : Finset J)
  let g (p : (V × J) × J) := p.1.1-v p.1.2+v p.2
  refine ⟨H.image g,card_image_le.trans_eq ?_,?_⟩
  · simp only [H,card_product,card_univ]
  intro ξ hξ h i j
  have hx : ‖ξ+v i-v j‖≤T := by
    linarith only [ht,hξ,hv i,hv j,norm_sub_le (ξ+v i) (v j),norm_add_le ξ (v i)]
  by_contra! hbad
  obtain ⟨x,xF,hx'⟩ := hF _ hx hbad
  apply h
  refine ⟨g ((x,i),j),Finset.mem_image.mpr ⟨((x,i),j),by simp [H,xF],rfl⟩,?_⟩
  change dist ξ (x-v i+v j) ≤ 1
  rw [dist_eq_norm] at hx' ⊢
  rwa [show ξ-(x-v i+v j)=ξ+v i-v j-x by abel]

theorem simultaneous (ν : Measure V) [IsProbabilityMeasure ν]
    (b : OrthonormalBasis ι ℝ V) (hN : 0<N) (ht : 0<τ)
    (hQ : 4*τ*Q≤1) (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (hb : ∀ x∈K, ‖x‖≤Q)
    (F : Finset V) (hF : ∀ x : V, ‖x‖≤T → B<‖fourier ν x‖ → Covered F x)
    (hr : S+2*(Fintype.card ι*((N:ℝ)*τ))≤T) :
    ∃ G : Finset V, G.card ≤ F.card * N^Fintype.card ι * N^Fintype.card ι ∧
      ∀ ξ : V, ‖ξ‖≤S → ¬Covered G ξ → ∀ (f : V → ℂ) (A : ℝ),
      Amplitude K f A →
      ‖transform ν f ξ‖ ≤ A*(meshError (Fintype.card ι) N τ+(N:ℝ)^Fintype.card ι*B) := by
  obtain ⟨G,hG,h⟩ := shift_cover ν F hF (vector b τ) (vector_norm b ht) hr
  rw [Fintype.card_fun,Fintype.card_fin] at hG
  exact ⟨G,hG,fun ξ hx hg _ _ hf => weighted_estimate ν b hN ht hQ hc ha hb hf (h ξ hx hg)⟩

end Visible
