import MovingExceptions.Analytic
import MovingExceptions.Planes
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Transport of analytic minors. Specialization at any real point
cannot increase the rank seen over the analytic fraction field. -/
namespace MovingExceptions
open Module Submodule Filter Topology

variable {X Y K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Field K]

noncomputable def pullAnalytic (Ω : Set X) (y : X → Y) (hy : AnalyticOnNhd ℝ y Ω) :
    analyticRing (Set.univ : Set Y) →ₐ[ℝ] analyticRing Ω where
  toFun f := ⟨fun x => f.val ⟨y x,trivial⟩, by
    obtain ⟨g,hg,he⟩ := f.property
    exact ⟨g ∘ y, hg.comp hy (fun _ _ => trivial),fun x => he ⟨y x,trivial⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem pullAnalytic_injective (Ω : Set X) (y : X → Y) (hy : AnalyticOnNhd ℝ y Ω)
    (hopen : (interior (y '' Ω)).Nonempty) :
    Function.Injective (pullAnalytic Ω y hy) := by
  obtain ⟨a,ha⟩ := hopen
  intro f g h
  obtain ⟨F,hF,hf⟩ := f.property
  obtain ⟨G,hG,hg⟩ := g.property
  have he : F =ᶠ[𝓝 a] G := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ha] with z hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [hf ⟨y x,trivial⟩,hg ⟨y x,trivial⟩]
    exact congrArg (fun u : analyticRing Ω => u.val ⟨x,hx⟩) h
  have hh := hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_univ
    (Set.mem_univ a) he
  exact Subtype.ext (funext fun t => (hf t).symm.trans ((hh t.property).trans (hg t)))

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

noncomputable def analyticPartial (f : (σ → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (i : σ) : analyticRing (Set.univ : Set (σ → ℝ)) :=
  ⟨fun x => gradientRow f x i,functorial⟩
where
  functorial : (fun x : (Set.univ : Set (σ → ℝ)) => gradientRow f x i) ∈
      analyticRing (Set.univ : Set (σ → ℝ)) := by
    refine ⟨fun x => gradientRow f x i,fun x _ => ?_,fun _ => rfl⟩
    let l : ((σ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
    exact (l.analyticAt _).comp (hf x trivial).fderiv

noncomputable def analyticGradient (φ : analyticRing (Set.univ : Set (σ → ℝ)) →+* K)
    (f : (σ → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ) (i : σ) :=
  φ (analyticPartial f hf i)

theorem analytic_rank (φ : analyticRing (Set.univ : Set (σ → ℝ)) →+* K)
    (hφ : Function.Injective φ) (A : Set ((σ → ℝ) → ℝ))
    (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ) (W : Submodule K (σ → K))
    (hg : ∀ f (hf : f ∈ A), analyticGradient φ f (ha f hf) ∈ W) (x : σ → ℝ) :
    finrank ℝ (gradientSpace A x) ≤ finrank K W := by
  let q := finrank ℝ (gradientSpace A x)
  obtain ⟨f,hf,hi⟩ := gradient_basis A x
  obtain ⟨c,hc⟩ := pivot_basis _ hi
  let R := analyticRing (Set.univ : Set (σ → ℝ))
  let M : Matrix (Fin q) (Fin q) R :=
    Matrix.of fun i j => analyticPartial (f i) (ha _ (hf i)) (c j)
  let e : R →+* ℝ :=
    ((Pi.evalAlgHom ℝ (fun _ : (Set.univ : Set (σ → ℝ)) => ℝ) ⟨x,trivial⟩).comp
      R.val).toRingHom
  have hdet : (e.mapMatrix M).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hc)).ne_zero
  have hM : M.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← e.map_det,hz,map_zero]
  have hK : (φ.mapMatrix M).det ≠ 0 := by
    rw [← φ.map_det]
    exact fun hz => hM (hφ (hz.trans (map_zero _).symm))
  let v (i : Fin q) : W := ⟨analyticGradient φ (f i) (ha _ (hf i)),hg _ (hf i)⟩
  have hl : LinearIndependent K v := by
    apply LinearIndependent.of_comp W.subtype
    apply LinearIndependent.of_comp (restrictCoords K c)
    exact Matrix.linearIndependent_rows_of_det_ne_zero hK
  simpa [q] using hl.fintype_card_le_finrank

end MovingExceptions
