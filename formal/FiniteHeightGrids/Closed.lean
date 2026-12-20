import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Compactness of effective coefficients does not follow by bounding both
masses and heights. On the positive support of a limit, factorization
is membership of logarithms in a finite-dimensional linear subspace.
Zeros may be erased, so no conditions on nonpositive edges are needed.
-/

noncomputable section
namespace FiniteHeightGrids

open Filter Topology Set

variable {R I J : Type*}

def logFactors (slot : R → I → J) : Set (R → I → ℝ) :=
  {a | ∃ (u : R → ℝ) (v : J → ℝ), ∀ r i,
    0 < a r i → Real.log (a r i) = u r + v (slot r i)}

def logSpace (slot : R → I → J) (S : Set (R × I)) :
    ((R → ℝ) × (J → ℝ)) →ₗ[ℝ] (S → ℝ) where
  toFun z e := z.1 e.val.1 + z.2 (slot e.val.1 e.val.2)
  map_add' x y := by
    ext
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' c z := by
    ext
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_add]

theorem factors_closed [Finite R] [Finite I] (slot : R → I → J) :
    IsClosed (logFactors slot) := by
  classical
  apply isClosed_of_closure_subset
  intro a ha
  let S := {e : R × I | 0 < a e.1 e.2}
  let L := logSpace slot S
  let f := 𝓝[logFactors slot] a
  haveI : f.NeBot := mem_closure_iff_nhdsWithin_neBot.mp ha
  have hid : Tendsto id f (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht (e : S) : Tendsto (fun b : R → I → ℝ => b e.val.1 e.val.2)
      f (𝓝 (a e.val.1 e.val.2)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hid e.val.1) e.val.2
  have hp : ∀ᶠ b in f, ∀ e : S, 0 < b e.val.1 e.val.2 := by
    rw [Filter.eventually_all]
    exact fun e => (ht e).eventually (lt_mem_nhds e.property)
  let z (b : R → I → ℝ) (e : S) := Real.log (b e.val.1 e.val.2)
  have hz : Tendsto z f (𝓝 (z a)) :=
    tendsto_pi_nhds.mpr fun e => (ht e).log (ne_of_gt e.property)
  have hf : ∀ᶠ b in f, b ∈ logFactors slot := self_mem_nhdsWithin
  have hm : z a ∈ L.range := by
    apply (L.range.closed_of_finiteDimensional).mem_of_tendsto hz
    filter_upwards [hf,hp] with b hb hbp
    obtain ⟨u,v,he⟩ := hb
    refine LinearMap.mem_range.mpr ⟨(u,v),?_⟩
    ext e
    exact (he _ _ (hbp e)).symm
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hm
  refine ⟨w.1,w.2,?_⟩
  intro r i hi
  exact (congrFun hw (⟨(r,i),hi⟩ : S)).symm

theorem factors_positive {slot : R → I → J} {a : R → I → ℝ}
    (h : a ∈ logFactors slot) :
    ∃ (μ : R → ℝ) (v : J → ℝ), (∀ r, 0 < μ r) ∧ (∀ j, 0 < v j) ∧
      ∀ r i, 0 < a r i → a r i = μ r * v (slot r i) := by
  obtain ⟨u,v,he⟩ := h
  refine ⟨fun r => Real.exp (u r),fun j => Real.exp (v j),
    fun _ => Real.exp_pos _,fun _ => Real.exp_pos _,?_⟩
  intro r i hi
  simpa only [Real.exp_log hi,Real.exp_add] using congrArg Real.exp (he r i hi)

end FiniteHeightGrids
