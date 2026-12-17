import GaussianPins.Grid

/-!
# The explicit 169-map counterexample

The conclusion states all geometric assumptions in the complex plane and
uses mathlib's Hausdorff dimension and one-dimensional Lebesgue measure.
-/
noncomputable section
open Complex Metric Set MeasureTheory
namespace GaussianPins
namespace System
variable {m : ℕ} (S : System m)

def unit : Circle := ⟨S.b / (S.N : ℂ), mem_sphere_zero_iff_norm.mpr (by
  rw [norm_div,S.hb,norm_real,Real.norm_of_nonneg S.pos.le,div_self S.pos.ne'])⟩

lemma base_as_product : S.b = (S.N : ℂ) * (S.unit : ℂ) := by
  have hn : (S.N:ℂ) ≠ 0 := by exact_mod_cast S.pos.ne'
  exact (mul_div_cancel₀ S.b hn).symm

lemma linear_part : S.b⁻¹ = ((S.N⁻¹:ℝ):ℂ) * (↑(S.unit⁻¹) : ℂ) := by
  rw [Circle.coe_inv,Complex.ofReal_inv,← mul_inv,← S.base_as_product]

lemma rotation_dense (h : residue S.b) : DenseRange (fun k : ℕ => S.unit⁻¹ ^ k) := by
  have hd := recurrent_rotation h S.base_as_product
  have h' : DenseRange (fun v : Circle => v⁻¹) := inv_surjective.denseRange
  simpa only [Function.comp_def,inv_pow] using h'.comp hd continuous_inv

end System

def tiny : System 169 where
  b := ⟨-117,44⟩
  N := 125
  digit := grid 6
  C := 12
  hN := by norm_num
  hb := by
    have he : ‖(⟨-117,44⟩ : ℂ)‖^2 = (125:ℝ)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (⟨-117,44⟩ : ℂ)]
  hC := by norm_num
  bd := by intro a; exact (grid_bound 6 a).trans (by norm_num)

lemma tiny_residue : residue tiny.b := by
  refine ⟨-24,8,?_,?_⟩ <;> norm_num [tiny]

lemma tiny_spaced : tiny.Spaced (1/2) := by
  refine ⟨by norm_num,fun a b h => ?_⟩
  exact le_trans (by norm_num [tiny]) (grid_gap 6 a b h)

/-- A compact, strongly separated homogeneous planar system with a dense
rotation group has dimension greater than one and zero projection length
on a dense Gδ set of directions. -/
theorem null_example : PlanarFailure := by
  have hd := recurrent_rotation tiny_residue tiny.base_as_product
  have ha : tiny.attractor.Nonempty :=
    ⟨tiny.code (fun _ => 0),Set.mem_range_self _⟩
  refine ⟨tiny.attractor,tiny.N⁻¹,tiny.unit⁻¹,tiny.digit,recurrent tiny.unit tiny.N,
    tiny.compact,ha,tiny.gt_one tiny_spaced (by norm_num [tiny]),
    inv_pos.mpr tiny.pos,tiny.small,tiny.rotation_dense tiny_residue, ?_,
    ?_, recurrent_Gdelta _ _,recurrent_dense hd tiny.pos,fun v hv => ?_⟩
  · rw [← tiny.linear_part]
    exact tiny.self_similar
  · rw [← tiny.linear_part]
    exact fun _ _ h => tiny.disjoint_first tiny_spaced h
  · exact tiny.null_projection tiny.base_as_product
      ⟨-117,44,by norm_num [tiny],by norm_num [tiny]⟩
      (grid_lattice 6) (by norm_num [tiny]) hv

end GaussianPins
