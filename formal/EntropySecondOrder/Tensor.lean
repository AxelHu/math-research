import EntropySecondOrder.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gaussian tensor tests on the two-noise probability space
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
namespace Normal

theorem tensor_mem (f g : H) :
    MemLp (fun z : ℝ × ℝ => f z.1 * g z.2) 2 (std.prod std) := by
  have hf := (Lp.memLp f).comp_measurePreserving
    (show MeasurePreserving Prod.fst (std.prod std) std from measurePreserving_fst)
  have hg := (Lp.memLp g).comp_measurePreserving
    (show MeasurePreserving Prod.snd (std.prod std) std from measurePreserving_snd)
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1 * g z.2) (std.prod std) :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  simp_rw [mul_pow]
  exact (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq

def tensor (f g : H) : PairH := (tensor_mem f g).toLp _

theorem tensor_ae (f g : H) :
    ⇑(tensor f g) =ᵐ[std.prod std] fun z => f z.1 * g z.2 :=
  (tensor_mem f g).coeFn_toLp

theorem std_inner (f g : H) :
    ⟪f,g⟫ = ∫ x, f x * g x ∂std := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm]
  rfl

theorem tensor_inner (f g v w : H) :
    ⟪tensor f v,tensor g w⟫ = ⟪f,g⟫ * ⟪v,w⟫ := by
  rw [std_inner,std_inner,← integral_prod_mul (fun x => f x * g x) (fun y => v y * w y),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tensor_ae f v,tensor_ae g w] with z hv hw
  rw [hv,hw]
  change g z.1 * w z.2 * (f z.1 * v z.2) = _
  ring

def lift (n : ℕ) : H →ₗᵢ[ℝ] PairH where
  toFun f := tensor f (mode n)
  map_add' f g := by
    apply Lp.ext
    have h : MeasurePreserving Prod.fst (std.prod std) std := measurePreserving_fst
    filter_upwards [tensor_ae (f+g) (mode n),Lp.coeFn_add (tensor f (mode n)) (tensor g (mode n)),
      tensor_ae f (mode n), tensor_ae g (mode n),
      h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)] with z hx he hf hg hu
    simp only [Function.comp_apply,Pi.add_apply] at hu he
    rw [hx,he,hf,hg,hu,add_mul]
  map_smul' c f := by
    apply Lp.ext
    have h : MeasurePreserving Prod.fst (std.prod std) std := measurePreserving_fst
    filter_upwards [tensor_ae (c • f) (mode n),Lp.coeFn_smul c (tensor f (mode n)),
      tensor_ae f (mode n),h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with z hx he hf hu
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hu he
    rw [RingHom.id_apply,hx,he,hf,hu,mul_assoc]
  norm_map' f := by
    have h : ⟪tensor f (mode n),tensor f (mode n)⟫ = ⟪f,f⟫ := by
      rw [tensor_inner,mode_inner,if_pos rfl,mul_one]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem lift_inner (i j : ℕ) (f g : H) :
    ⟪lift i f,lift j g⟫ = if i=j then ⟪f,g⟫ else 0 := by
  change ⟪tensor f (mode i),tensor g (mode j)⟫ = _
  rw [tensor_inner,mode_inner]
  split <;> simp

end Normal
end EntropySecondOrder
