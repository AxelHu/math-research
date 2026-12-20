import ExposureLength.CommonLaw

/-! The contact criterion implies the ratio criterion without
changing either the initial support or the subcone. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

variable [FiniteDimensional ℝ E]

theorem fixed_estimate (hc : ConeHyp K) (hg : g ∈ DualPos K)
    (hx : X ⊆ K) (hr : Region X) (r : ℕ) :
    ∃ h ∈ normals K (terminal K X g r),
      ∀ q ∈ normals K (terminal K X g r), ∀ z ∈ K, q z = 0 →
        g z ≤ ‖LinearMap.toContinuousLinearMap (q-g)‖ * h z := by
  obtain ⟨F,T,ht,hb,_,_,hn⟩ := realize hc hg hx hr r
  obtain ⟨h,hh,hctrl⟩ := face_gauge K T
  have hg' : g ∈ DualFace K T := fun z hz =>
    ⟨hg _ hz,fun h0 => le_antisymm ((hb _ hz).2.trans_eq h0) (hg _ hz)⟩
  refine ⟨h,hn.le hh,?_⟩
  intro q hq z hz h0
  have hm : q-g ∈ Submodule.span ℝ (DualFace K T) :=
    Submodule.sub_mem _ (Submodule.subset_span (hn.ge hq)) (Submodule.subset_span hg')
  have hu := hctrl (q-g) hm z hz
  rwa [LinearMap.sub_apply,h0,zero_sub,abs_neg,abs_of_nonneg (hg _ hz)] at hu

theorem fixed_pair (hc : ConeHyp K) (hg : g ∈ DualPos K)
    (hx : X ⊆ K) (hr : Region X)
    (he : nearby X g (normals K (terminal K X g r))) :
    ∃ h ∈ normals K (terminal K X g r), ratio X g h := by
  obtain ⟨h,hh,hb⟩ := fixed_estimate hc hg hx hr r
  refine ⟨h,hh,?_⟩
  intro c hc'
  have hp := add_pos_of_nonneg_of_pos hc' one_pos
  obtain ⟨q,hq,hn,z,hz,h0,hpos⟩ := he _ (inv_pos.mpr hp)
  have hu := (hb q hq z (hx hz) h0).trans
    (mul_le_mul_of_nonneg_right hn.le (hh.1 z (hx hz)))
  rw [le_inv_mul_iff₀ hp] at hu
  exact ⟨z,hz,hpos,by linarith only [hu,hpos]⟩

theorem terminal_steps (hc : ConeHyp K) (hx : Region X) (hg : g ∈ DualPos K) (r : ℕ) :
    ∃ n ≤ r+1, Steps K (terminal K X g r) n := by
  have hstep : ∀ (A : Set E), Region A → ∀ (u : E →ₗ[ℝ] ℝ), u ∈ DualPos A →
      ∀ (B : Set E) (n : ℕ), Steps (cut A u) B n → ∃ k ≤ n+1, Steps A B k := by
    intro A _ u hu B n hs
    by_cases hp : ∃ z ∈ A, 0 < u z
    · exact ⟨n+1,le_rfl,Steps.next ⟨u,hu,rfl,hp⟩ hs⟩
    push Not at hp
    have he : cut A u = A :=
      Set.Subset.antisymm (fun _ hz => hz.1)
        (fun z hz => ⟨hz,le_antisymm (hp z hz) (hu z hz)⟩)
    rw [he] at hs
    exact ⟨n,Nat.le_succ _,hs⟩
  have inner : ∀ (A : Set E), Region A → ∃ n ≤ r, Steps A (descend X r A) n := by
    induction r with
    | zero => exact fun A _ => ⟨0,le_rfl,Steps.stop A⟩
    | succ r ih =>
      intro A ha
      obtain ⟨n,hn,hs⟩ := ih _ (step_region X ha)
      obtain ⟨u,hu,he⟩ := exposing_step X A
      have ht : Steps (cut A u) (descend X (r+1) A) n := by
        rw [← he,descend]
        exact hs
      obtain ⟨k,hk,hs'⟩ := hstep A ha u hu.1 _ n ht
      exact ⟨k,by omega,hs'⟩
  have hk := of_hyp hc
  obtain ⟨n,hn,hs⟩ := inner _ (cut_region hk g)
  obtain ⟨k,hk',hs'⟩ := hstep _ hk g hg _ n hs
  rw [terminal,← descend_eq hx (cut_region hk g)]
  exact ⟨k,by omega,hs'⟩

end TangentChains.Difference
