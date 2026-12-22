import CutOverlaps.PairCurveLocal
import CutOverlaps.PairCurveSeparated

/-! Localize the whole support by one word. A nonzero slope
on its image then yields a uniform lower bound on the original
support by comparing secants with the derivative scale. -/

noncomputable section
open Set Filter Topology Metric Function MobiusOverlaps.Cuts
namespace CutOverlaps.Curve.Model
open TestGeometry

variable {A : Type*} [Nonempty A] {Ω Z : Set ℂ} {f : A → ℂ → ℂ}
    (m : Model Ω f) (d : Distortion.Data f Z)
    (origin : (0:ℂ) ∈ Z) (sub : Z ⊆ m.locus)

include d origin sub in
theorem window {j : A} (moves : f j 0 ≠ 0) :
    ∃ a : A, ∃ l : ℕ, ∃ T : Word A l, ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ Z, ∀ y ∈ Z, c * dist x y ≤
        dist (reading (f a) (product f T x)) (reading (f a) (product f T y)) := by
  obtain ⟨a,n,nz⟩ := m.hit moves
  let z := (f m.ref)^[n] (f j 0)
  have hz : z ∈ Z := (d.forward m.ref).iterate n (d.forward j origin)
  obtain ⟨K,pos,near⟩ := m.inverse_log a (sub hz) nz
  obtain ⟨ε,pe,good⟩ := Metric.eventually_nhds_iff.mp near
  have tiny := tendsto_pow_atTop_nhds_zero_of_lt_one d.small.1.le d.small.2
  have tail : Tendsto (fun k => radius d ((n+1)+k)) atTop (𝓝 0) := by
    simpa only [radius,add_comm (n+1),Function.comp_def,zero_mul] using
      ((tiny.comp (tendsto_add_atTop_nat (n+1))).mul_const (diam Z))
  obtain ⟨k,hk⟩ := (tail.eventually (gt_mem_nhds pe)).exists
  let T := Fin.append (Fin.append (fun _ : Fin n => m.ref) (fun _ : Fin 1 => j))
    (fun _ : Fin k => m.ref)
  have exactValue : product f T 0 = z := by
    unfold T z
    rw [product_append,product_append,product_repeat,product_repeat,product_repeat,iterate_one,
      comp_apply,comp_apply,iterate_fixed m.fixes]
  have close (x : ℂ) (hx : x ∈ Z) : dist (product f T x) z < ε := by
    rw [←exactValue]
    exact (cylinder_bound d T hx origin).trans_lt hk
  have pm := zero_lt_one.trans_le d.large
  have ps : 0 < Step.size f Z T := (Continuations.scale_bounds d ⟨_,origin⟩
    (extend T) _).1
  refine ⟨a,_,T,Step.size f Z T / (d.maximum*d.maximum) / K,
    div_pos (div_pos ps (mul_pos pm pm)) pos,?_⟩
  intro x hx y hy
  have hxy : dist (product f T x,product f T y) (z,z) < ε := by
    rw [Prod.dist_eq]
    exact max_lt (close x hx) (close y hy)
  have bound := good hxy (sub (forward d T hx)) (sub (forward d T hy))
  rw [div_mul_eq_mul_div,div_le_iff₀' pos]
  exact (secants d T hx hy).1.trans bound

end CutOverlaps.Curve.Model
