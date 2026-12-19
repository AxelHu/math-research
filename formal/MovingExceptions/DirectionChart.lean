import MovingExceptions.FourVariables
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! An explicit family of coefficient triples with a varying
one-dimensional common null direction. The chart and its inverse are
smooth on positive pivot half-spaces, giving the actual Hausdorff count. -/
namespace MovingExceptions.FourVariables
open Module Set

abbrev Pure := Unit ⊕ (Fin 2 × Fin 20)
abbrev Parameters := (Fin 3 → Pure → ℝ) × (Fin 3 → Fin 4 → ℝ) × ℝ
abbrev Rows := Fin 3 → Term → ℝ

def mixed (i : Fin 2) (d : Fin 4) : Term := .inr (.inr (i,d))

noncomputable def encode (p : Parameters) (u : Fin 3) : Term → ℝ
  | .inl z => p.1 u (.inl z)
  | .inr (.inl z) => p.1 u (.inr z)
  | .inr (.inr (i,d)) => if i = 0 then p.2.1 u d else p.2.2 * p.2.1 u d

noncomputable def decode (a : Rows) : Parameters :=
  (fun u j => match j with
    | .inl z => a u (.inl z)
    | .inr z => a u (.inr (.inl z)),
   fun u d => a u (mixed 0 d),
   a 0 (mixed 1 0) / a 0 (mixed 0 0))

def good : Set Parameters := {p | 0 < p.2.1 0 0}
def pivot : Set Rows := {a | 0 < a 0 (mixed 0 0)}

theorem recover {p : Parameters} (hp : p ∈ good) : decode (encode p) = p := by
  apply Prod.ext
  · funext u j
    cases j <;> rfl
  · apply Prod.ext
    · rfl
    · have h : p.2.1 0 0 ≠ 0 := ne_of_gt hp
      change p.2.2 * p.2.1 0 0 / p.2.1 0 0 = p.2.2
      exact mul_div_cancel_right₀ _ h

theorem encode_smooth : ContDiff ℝ 1 encode := by
  refine contDiff_pi.mpr fun u => contDiff_pi.mpr fun j => ?_
  rcases j with z|z|⟨i,d⟩
  · simp only [encode]
    fun_prop
  · simp only [encode]
    fun_prop
  · by_cases h : i = 0 <;> simp only [encode,h,if_true,if_false] <;> fun_prop

theorem decode_smooth : ContDiffOn ℝ 1 decode pivot := by
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · apply contDiffOn_pi.mpr
    intro u
    apply contDiffOn_pi.mpr
    rintro (j|j) <;> fun_prop
  · fun_prop
  · apply ContDiffOn.div
    · fun_prop
    · fun_prop
    · exact fun _ ha => ne_of_gt ha

theorem chart_dimensions :
    finrank ℝ Rows = 147 ∧ finrank ℝ Parameters = 136 := by
  simp [Rows,Parameters,Pure,Term,finrank_pi_fintype,Module.finrank_prod]

theorem chart_dimension : dimH (encode '' good) = 136 := by
  have hgood : IsOpen good := isOpen_lt continuous_const (by fun_prop)
  let p : Parameters := (0,fun _ _ => 1,0)
  have hp : p ∈ good := zero_lt_one (α := ℝ)
  have hd : dimH good = 136 := by
    rw [Real.dimH_of_mem_nhds (hgood.mem_nhds hp),chart_dimensions.2]
    norm_num
  have hc : Convex ℝ pivot := by
    exact convex_halfSpace_gt (f := fun a : Rows => a 0 (mixed 0 0))
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
  have hi : encode '' good ⊆ pivot := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp
  have hh : decode '' (encode '' good) = good := by
    rw [image_image]
    exact Eq.trans (image_congr (fun _ hp => recover hp)) (image_id good)
  have hb := decode_smooth.dimH_image_le hc hi
  rw [hh,hd] at hb
  have ht := encode_smooth.contDiffOn.dimH_image_le convex_univ (subset_univ good)
  exact le_antisymm (ht.trans_eq hd) hb

theorem ambient_codimension :
    dimH (encode '' good) + 11 = dimH (Set.univ : Set Rows) := by
  rw [chart_dimension,Real.dimH_univ_eq_finrank,chart_dimensions.1]
  norm_num

end MovingExceptions.FourVariables
