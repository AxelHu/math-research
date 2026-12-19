import PeakFlat.PeakProjectionGeometry
import PeakFlat.ActualMeshRate
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Orthogonal reduction preserves the actual Fourier peak if a near-maximal
unbounded sequence is asymptotically tangent to the invariant subspace. -/
noncomputable section
namespace PeakFlat.PeakProjectionMeasure
open MeasureTheory Measure Filter Set Topology Metric ActualFourierLaw ActualMeshRate
open PeakProjectionGeometry LowPassSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]


theorem fourier_orthogonalProjection (W : Submodule ℝ V) [MeasurableSpace W] [BorelSpace W] (ν : Measure V) (u : W) :
    fourier (ν.map W.orthogonalProjection) u = fourier ν (u : V) := by
  have hPmeas : Measurable W.orthogonalProjection := W.orthogonalProjection.continuous.measurable
  have hPhase : Measurable (phase (V:=W) u) := by
    unfold phase
    fun_prop
  rw [fourier_eq_integral,fourier_eq_integral,integral_map hPmeas.aemeasurable hPhase.aestronglyMeasurable]
  congr 1
  funext x
  have hP : W.starProjection (u : V) = u := Submodule.starProjection_eq_self_iff.mpr u.2
  unfold phase
  rw [show inner ℝ (W.orthogonalProjection x) u = inner ℝ (W.starProjection x) (u : V) from by
    rw [Submodule.starProjection_apply]; rfl, W.inner_starProjection_left_eq_right,hP]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem peak_eventually_lt [Nontrivial V] (ν : Measure V) [IsProbabilityMeasure ν]
    {b : ℝ} (h : peakHeight ν<b) :
    ∃ R : ℝ,∀ x : V,R≤‖x‖ → ‖fourier ν x‖<b := by
  have H : ∀ᶠ x in infinity V, ‖fourier ν x‖<b := eventually_lt_of_limsup_lt h
    ⟨1,eventually_map.mpr (Eventually.of_forall (fourier_norm_le_one ν))⟩
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp H)
  exact ⟨R,fun x hx => hR _ hx x rfl⟩

theorem peakHeight_projection_le [Nontrivial V] (W : Submodule ℝ V) [Nontrivial W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure V) [IsProbabilityMeasure ν] :
    peakHeight (ν.map W.orthogonalProjection)≤peakHeight ν := by
  let ν' := ν.map W.orthogonalProjection
  letI : IsProbabilityMeasure ν' :=
    Measure.isProbabilityMeasure_map W.orthogonalProjection.continuous.aemeasurable
  by_contra! H
  let b := (peakHeight ν'+peakHeight ν)/2
  have h1 : peakHeight ν<b := by
    have H' : peakHeight ν<peakHeight ν' := H
    dsimp only [b]; linarith
  have h2 : b<peakHeight ν' := by
    have H' : peakHeight ν<peakHeight ν' := H
    dsimp only [b]; linarith
  obtain ⟨R,hR⟩ := peak_eventually_lt ν h1
  obtain ⟨x,hx,Hx⟩ := near_peakHeight ν' R (peakHeight ν'-b) (sub_pos.mpr h2)
  have Hx' := hR (x : V) hx
  rw [←fourier_orthogonalProjection W ν x] at Hx'
  change ‖fourier ν' x‖<b at Hx'
  linarith

theorem peakHeight_orthogonal_reduction [Nontrivial V]
    (W : Submodule ℝ V) [MeasurableSpace W] [BorelSpace W] (ν : Measure V) [IsProbabilityMeasure ν] {J : Type*}
    (B : Finset J) (p : J → ℝ) (hp : ∀ j∈B,0≤p j) (hm : ∑ j∈B,p j=1)
    (L : J → (V →L[ℝ] V)) (c : J → V → ℂ)
    (hc : ∀ j∈B,∀ x,‖c j x‖=1)
    (hEq : ∀ x,fourier ν x=∑ j∈B,(p j:ℂ)*c j x*fourier ν (L j x))
    (r : J → ℝ) {a b : ℝ} (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hr : ∀ j∈B,a≤r j ∧ r j≤b)
    (hNorm : ∀ j∈B,∀ x,‖L j x‖=r j*‖x‖)
    (hComm : ∀ j∈B,∀ x,L j (W.starProjection x)=W.starProjection (L j x))
    (ξ : ℕ → V) (hξ : Tendsto (fun n=>‖ξ n‖) atTop atTop)
    (hPeak : Tendsto (fun n=>‖fourier ν (ξ n)‖) atTop (𝓝 (peakHeight ν)))
    (hErr : Tendsto (fun n=>‖ξ n-W.starProjection (ξ n)‖/‖ξ n‖) atTop (𝓝 0)) :
    Nontrivial W ∧ peakHeight (ν.map W.orthogonalProjection)=peakHeight ν := by
  let χ := fourier ν
  let P := W.starProjection
  have hTrans (j : J) (hj : j∈B) (x : V) : ‖L j x-P (L j x)‖=r j*‖x-P x‖ := by
    rw [←hComm j hj,←map_sub,hNorm j hj]
  have hEnough (S ε : ℝ) (hε : 0<ε) : ∃ u : W,
      S≤‖u‖ ∧ 0<‖u‖ ∧ peakHeight ν-ε<‖fourier (ν.map W.orthogonalProjection) u‖ := by
    let R := (2/a)*max S 1
    have hR : 0<R := mul_pos (div_pos (by norm_num) ha) (one_pos.trans_le (le_max_right _ _))
    have hη : 0<ε/2 := by positivity
    have hC := (isCompact_closedBall (0:V) R).uniformContinuousOn_of_continuous
      (fourier_continuous ν).norm.continuousOn
    obtain ⟨d,hd,hU⟩ := Metric.uniformContinuousOn_iff.mp hC (ε/2) hη
    let δ := min (a/2) (d/(2*R))
    have hδ : 0<δ := lt_min (by positivity) (by positivity)
    have hδR : δ*R≤d/2 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans_eq ?_
      field_simp [hR.ne']
    have hδa : δ≤a/2 := min_le_left _ _
    have hA := hξ.eventually (eventually_ge_atTop R)
    have hB := (tendsto_order.mp hPeak).1 _ (show peakHeight ν-ε/2<peakHeight ν by linarith)
    have hD := (tendsto_order.mp hErr).2 _ hδ
    obtain ⟨n,hn,hBn,hDn⟩ := (hA.and (hB.and hD)).exists
    have hn' : 0<‖ξ n‖ := hR.trans_le hn
    have hDn' : ‖ξ n-P (ξ n)‖≤δ*‖ξ n‖ :=
      le_of_lt ((div_lt_iff₀ hn').mp hDn)
    obtain ⟨y,hyL,hyU,hyG,hyD⟩ :=
      stop_small_transverse B p hp hm (fun j x=>L j x) χ c hc hEq P r ha hb hb' hR
        hr hNorm hTrans (ξ n) hn hδ.le hDn'
    let u := W.orthogonalProjection y
    have hu : (u : V)=P y := (Submodule.starProjection_apply W y).symm
    have hyu : ‖(u : V)‖≤R :=
      (Submodule.norm_orthogonalProjection_apply_le W y).trans hyU
    have hdist : dist y (u : V)<d := by
      rw [dist_eq_norm,hu]
      exact (hyD.trans hδR).trans_lt (by linarith)
    have hVal := hU y (mem_closedBall_zero_iff.mpr hyU) (u : V)
      (mem_closedBall_zero_iff.mpr hyu) hdist
    rw [Real.dist_eq] at hVal
    have hval' : ‖fourier ν y‖-‖fourier ν (u : V)‖<ε/2 := (abs_lt.mp hVal).2
    have hsum : ‖y‖≤‖y-P y‖+‖(u : V)‖ := by
      simpa only [hu,sub_add_cancel] using (norm_add_le (y-P y) (P y))
    have hδy : ‖y-P y‖≤(a/2)*R := hyD.trans (mul_le_mul_of_nonneg_right hδa hR.le)
    have he : (a/2)*R=max S 1 := by dsimp only [R]; field_simp [ha.ne']
    have hLower : max S 1≤‖(u : V)‖ := by linarith only [hδy,hyL,hsum,he]
    have hB' : peakHeight ν-ε/2<‖fourier ν y‖ := hBn.trans_le hyG
    refine ⟨u,(le_max_left S 1).trans hLower,
      one_pos.trans_le ((le_max_right S 1).trans hLower),?_⟩
    rw [fourier_orthogonalProjection]
    linarith only [hB',hval']
  obtain ⟨u,_,hu,_⟩ := hEnough 1 1 one_pos
  letI : Nontrivial W := ⟨⟨u,0,norm_pos_iff.mp hu⟩⟩
  refine ⟨inferInstance,le_antisymm (peakHeight_projection_le W ν) ?_⟩
  let ν' := ν.map W.orthogonalProjection
  letI : IsProbabilityMeasure ν' :=
    Measure.isProbabilityMeasure_map W.orthogonalProjection.continuous.aemeasurable
  by_contra! H
  change peakHeight ν'<peakHeight ν at H
  let c := (peakHeight ν'+peakHeight ν)/2
  have h1 : peakHeight ν'<c := by dsimp only [c]; linarith
  have h2 : c<peakHeight ν := by dsimp only [c]; linarith
  obtain ⟨R,hR⟩ := peak_eventually_lt ν' h1
  obtain ⟨x,hx,_,Hx⟩ := hEnough R (peakHeight ν-c) (sub_pos.mpr h2)
  have hRx := hR x hx
  change _<‖fourier ν' x‖ at Hx
  linarith

#print axioms fourier_orthogonalProjection
#print axioms peakHeight_orthogonal_reduction
end PeakFlat.PeakProjectionMeasure
