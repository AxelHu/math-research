import ExposureLength.PairUnit

/-! A minimizing contact along a fixed inward direction detects
any exterior point. Compactness then gives a finite description. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable [FiniteDimensional ℝ E]

theorem first_contact (hk : ConeHyp K) (hs : Submodule.span ℝ K = ⊤) (hx : x ∉ K) :
    ∃ y ∈ K, ∃ w ∈ units K, w y = 0 ∧ ∀ q ∈ units K, q y = 0 → q x < 0 := by
  obtain ⟨e,he⟩ := strict_direction hs
  obtain ⟨p,hp,hneg⟩ := unit_separate hk hx
  have hv (y : E) : Continuous (fun w : E →L[ℝ] ℝ => w y) :=
    (ContinuousLinearMap.apply ℝ ℝ y).continuous
  have hc : ContinuousOn (fun w : E →L[ℝ] ℝ => w x / w e) (units K) :=
    (hv _).continuousOn.div (hv _).continuousOn (fun w hw => (he w hw).ne')
  obtain ⟨w,hw,hmin⟩ := (compact_units K).exists_isMinOn ⟨p,hp⟩ hc
  let t := w x / w e
  have ht : t < 0 := (hmin hp).trans_lt (div_neg_of_neg_of_pos hneg (he _ hp))
  let y := x - t • e
  have hy : y ∈ K := by
    by_contra hn
    obtain ⟨q,hq,hq'⟩ := unit_separate hk hn
    have hle : t ≤ q x / q e := hmin hq
    have hb := (le_div_iff₀ (he _ hq)).mp hle
    rw [show y = x - t • e from rfl,map_sub,map_smul,smul_eq_mul] at hq'
    exact hq'.not_ge (sub_nonneg.mpr hb)
  refine ⟨y,hy,w,hw,?_,?_⟩
  · unfold y t
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (he _ hw).ne',sub_self]
  intro q hq h0
  unfold y at h0
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h0
  exact h0.trans_lt (mul_neg_of_neg_of_pos ht (he _ hq))

theorem no_escape_poly (hk : ConeHyp K) (hs : Submodule.span ℝ K = ⊤) (hn : ¬escape K) :
    polyhedral K := by
  choose δ hδ hlocal using (fun p : units K =>
    no_escape hn (u := p.val.toLinearMap) p.property.2)
  let W (p : units K) := Metric.ball p.val (δ p)
  have hcov : units K ⊆ ⋃ p, W p := fun w hw =>
    Set.mem_iUnion.mpr ⟨⟨w,hw⟩,Metric.mem_ball_self (hδ _)⟩
  obtain ⟨F,hF⟩ := (compact_units K).elim_finite_subcover W
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨F.image (fun p => p.val.toLinearMap),fun x => ⟨?_,?_⟩⟩
  · rintro hx f hf
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    exact p.property.2 _ hx
  intro hm
  by_contra hx
  obtain ⟨y,hy,w,hw,hwy,hlt⟩ := first_contact hk hs hx
  obtain ⟨p,hp,hball⟩ := Set.mem_iUnion₂.mp (hF hw)
  have hnorm : ‖w-p.val‖ < δ p := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hball
  have hpy : p.val y = 0 :=
    hlocal p w.toLinearMap hw.2 hnorm y hy hwy
  exact (hlt p.val p.property hpy).not_ge
    (hm _ (Finset.mem_image_of_mem (fun p : units K => p.val.toLinearMap) hp))

theorem nonpoly_escape (hk : ConeHyp K) (hs : Submodule.span ℝ K = ⊤)
    (hn : ¬polyhedral K) : escape K :=
  Classical.byContradiction fun he => hn (no_escape_poly hk hs he)

theorem nonpoly_drift (hk : ConeHyp K) (hs : Submodule.span ℝ K = ⊤)
    (hn : ¬polyhedral K) : drift K :=
  Classical.byContradiction fun hd => no_drift_no_escape hd (nonpoly_escape hk hs hn)

end TangentChains.Pair
