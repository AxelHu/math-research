import DistinctPressure.DirectChartWord
import DistinctPressure.StationaryBernoulli
import Mathlib.Tactic.LinearCombination

noncomputable section

open Set Filter
open scoped Topology

namespace DistinctPressure

variable {u v : ℝ} {ι : Type*}

/-- The affine normalization law follows from the convergence of the
normalized values alone. Pass the three-point identity to the limit,
avoiding division by the shrinking scales of finite words. -/
theorem chart_limit_step (huv : u < v) (h : MarkerChart (Icc u v))
    (f : ι → MarkerChart (Icc u v)) (hm : ∀ i, MapsTo (f i).C (Icc u v) (Icc u v))
    (α β : ∀ n : ℕ, (Fin (n+1) → ι) → ℝ) (U : (ℕ → ι) → MarkerChart (Icc u v))
    (hc : ∀ ω, Tendsto (fun n => wordData h f hm α β n ω) atTop (𝓝 (U ω).data))
    (i : ι) (ω : ℕ → ι) :
    ∃ a b, ∀ x ∈ Icc u v, (U (prependLetter (i, ω))).C x =
      a * (U ω).C ((f i).C x) + b := by
  let ω' := prependLetter (i, ω)
  let P := fun x => (U ω).C ((f i).C x)
  let Q := (U ω').C
  have hu : u ∈ Icc u v := left_mem_Icc.mpr huv.le
  have hv : v ∈ Icc u v := right_mem_Icc.mpr huv.le
  have hne : P v - P u ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h' := (U ω).injOn (hm i hv) (hm i hu) he
    exact huv.ne ((f i).injOn hv hu h').symm
  let A := fun n (x : Icc u v) => (wordData h f hm α β n ω).1 ⟨(f i).C x, hm i x.property⟩
  let B := fun n (x : Icc u v) => (wordData h f hm α β (n+1) ω').1 x
  have ha (x : Icc u v) : Tendsto (fun n => A n x) atTop (𝓝 (P x)) :=
    ((continuous_fst.tendsto (U ω).data).comp (hc ω)).eval_const ⟨_, hm i x.property⟩
  have hb (x : Icc u v) : Tendsto (fun n => B n x) atTop (𝓝 (Q x)) :=
    (((continuous_fst.tendsto (U ω').data).comp (hc ω')).eval_const x).comp
      (tendsto_add_atTop_nat 1)
  let a := (Q v - Q u) / (P v - P u)
  refine ⟨a, Q u - a * P u, ?_⟩
  intro x hx
  let x₀ : Icc u v := ⟨u,hu⟩
  let x₁ : Icc u v := ⟨v,hv⟩
  let y : Icc u v := ⟨x,hx⟩
  have he (n : ℕ) : (B n y - B n x₀) * (A n x₁ - A n x₀) =
      (B n x₁ - B n x₀) * (A n y - A n x₀) := by
    let w := fun k : Fin (n+1) => ω k
    let w' := fun k : Fin (n+1+1) => ω' k
    let z := fun t => (wordChart h f hm n w).C ((f i).C t)
    let p := fun t => α n w * z t + β n w
    let q := fun t => α (n+1) w' * z t + β (n+1) w'
    change (q x - q u) * (p v - p u) = (q v - q u) * (p x - p u)
    unfold p q
    ring
  have ht := ((hb y).sub (hb x₀)).mul ((ha x₁).sub (ha x₀))
  have ht' := ((hb x₁).sub (hb x₀)).mul ((ha y).sub (ha x₀))
  have hlim : (Q x - Q u) * (P v - P u) = (Q v - Q u) * (P x - P u) :=
    tendsto_nhds_unique (ht.congr he) ht'
  change Q x = a * P x + (Q u - a * P u)
  unfold a
  field_simp
  linear_combination hlim

end DistinctPressure
