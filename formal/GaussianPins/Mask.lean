import GaussianPins.Rotations
import GaussianPins.Series
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Recurrent masks force a null projection

The half-period translations excluded by the masks tend to zero. This
lets us use the additive Steinhaus theorem rather than a differentiation
theorem, and proves nullity of the set, not just singularity of a law.
-/
noncomputable section
open MeasureTheory Set Complex Filter Topology Metric
open scoped Pointwise
namespace GaussianPins

def project (v : Circle) (z : ℂ) : ℝ := ((v : ℂ) * z).re

lemma continuous_project (v : Circle) : Continuous (project v) :=
  Complex.continuous_re.comp (continuous_const.mul continuous_id)

namespace System
variable {m : ℕ} (S : System m)

lemma prefix_lattice (hb : lattice S.b) (hd : ∀ a, lattice (S.digit a))
    (x : ℕ → Fin m) (k : ℕ) :
    ∃ w, lattice w ∧ S.b^k * S.code x = w + S.b⁻¹ * S.code (fun j => x (j+k+1)) := by
  induction k generalizing x with
  | zero =>
    refine ⟨_, hd (x 0), ?_⟩
    rw [pow_zero, one_mul]
    exact S.shift x
  | succ k ih =>
    obtain ⟨w,hw,e⟩ := ih (fun j => x (j+1))
    refine ⟨_, ((hb.pow (k+1)).mul (hd (x 0))).add hw, ?_⟩
    rw [S.shift x, step, mul_add, ← mul_assoc, pow_succ, mul_assoc _ _ S.b⁻¹,
      mul_inv_cancel₀ S.b_ne, mul_one, e, add_assoc]
    rfl

lemma displaced {u v : Circle} (hu : S.b = (S.N : ℂ) * (u : ℂ))
    {k : ℕ} (hk : ‖(v : ℂ) - (u : ℂ)^k‖ < (S.N^k)⁻¹ ^ 2) (z : ℂ) :
    |S.N^k * project v z - (S.b^k * z).re| ≤ (S.N^k)⁻¹ * ‖z‖ := by
  have h : 0 < S.N^k := pow_pos S.pos _
  have he : S.N^k * project v z - (S.b^k * z).re =
      (((S.N^k : ℝ) : ℂ) * ((v : ℂ) - (u : ℂ)^k) * z).re := by
    rw [hu, mul_pow, Complex.ofReal_pow, mul_sub, sub_mul, mul_assoc, Complex.sub_re,
       ← Complex.ofReal_pow, Complex.mul_re (_ : ℝ) _, Complex.ofReal_re, Complex.ofReal_im,
       zero_mul, sub_zero, mul_assoc, Complex.mul_re (_ : ℝ) _,
       Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [he]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hk.le h.le).trans_eq (by field_simp)

lemma masked {u v : Circle} (hu : S.b = (S.N : ℂ) * (u : ℂ))
    (hb : lattice S.b) (hd : ∀ a, lattice (S.digit a))
    {k : ℕ} (hk : ‖(v : ℂ) - (u : ℂ)^k‖ < (S.N^k)⁻¹ ^ 2)
    (ht : (S.N^k)⁻¹ * (S.C / (1 - S.N⁻¹)) + S.C / (S.N-1) < 1/4)
    {a : ℝ} (ha : a ∈ project v '' S.attractor) :
    ∃ z : ℤ, |S.N^k * a - z| < 1/4 := by
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := ha
  obtain ⟨w,⟨z,_,hz,_⟩,he⟩ := S.prefix_lattice hb hd x k
  use z
  refine lt_of_le_of_lt ?_ ht
  have hm := S.displaced hu hk (S.code x)
  have hm' := mul_le_mul_of_nonneg_left (S.code_bound x) (inv_nonneg.mpr (pow_pos S.pos k).le)
  refine (abs_sub_le _ (S.b^k * S.code x).re _).trans (add_le_add (hm.trans hm') ?_)
  rw [he, Complex.add_re,hz, add_sub_cancel_left]
  exact (abs_re_le_norm _).trans (S.tail_bound _)

theorem null_projection {u v : Circle} (hu : S.b = (S.N : ℂ) * (u : ℂ))
    (hb : lattice S.b) (hd : ∀ a, lattice (S.digit a)) (hC : S.C / (S.N-1) < 1/4)
    (hv : v ∈ recurrent u S.N) : volume (project v '' S.attractor) = 0 := by
  by_contra hn
  have ht : Tendsto (fun k : ℕ => (S.N^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt S.hN)
  have ht' := (ht.mul_const (S.C / (1 - S.N⁻¹))).add_const (S.C / (S.N-1))
  rw [zero_mul,zero_add] at ht'
  have hy := (ht.div_const 2)
  rw [zero_div] at hy
  have hst := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _
    (S.compact.image (continuous_project v)).measurableSet (pos_of_ne_zero hn)
  obtain ⟨l,hl⟩ := eventually_atTop.1
    ((ht'.eventually (gt_mem_nhds hC)).and (hy.eventually hst))
  obtain ⟨k,hle,hk⟩ := hits_often hv l
  obtain ⟨htk,hy'⟩ := hl k hle
  obtain ⟨x,hx,y,hy,e⟩ := Set.mem_sub.mp hy'
  obtain ⟨a,ha⟩ := S.masked hu hb hd hk htk hx
  obtain ⟨b,hb'⟩ := S.masked hu hb hd hk htk hy
  have de : S.N^k*x - S.N^k*y = 1/2 := by
    rw [← mul_sub,e]
    change S.N^k * ((S.N^k)⁻¹ / 2) = _
    have := pow_pos S.pos k
    field_simp
  rw [abs_lt] at ha hb'
  rcases le_or_gt a b with h|h
  · have h' : (a:ℝ) ≤ b := by exact_mod_cast h
    linarith
  · have h' : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith

end System
end GaussianPins
