import EntropySecondOrder.Completeness
import EntropySecondOrder.Coordinates

/-!
# Finite signals and weighted Gaussian observations

A vector of noise functions is indexed by the realized signal label.
Both its Gaussian coefficients and the norm of its mean are used below.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

structure Signal (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  Z : Ω → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)

def pair (F G : Ω → H) := ∑ i, S.w i * ⟪F i,G i⟫

def mean (F : Ω → H) := ∑ i, S.w i • F i

def coeff (F : Ω → H) (k : ℕ) := ⟪mode k,S.mean F⟫

def block (d : ℕ) (F : Ω → H) : V d := WithLp.toLp 2 (fun i : I d => S.coeff F (degree i))

def kept (d : ℕ) (F : Ω → H) := ∑ i ∈ range (d+2), S.coeff F i ^ 2

theorem pair_symm (F G : Ω → H) : S.pair F G = S.pair G F := by
  unfold pair
  exact sum_congr rfl fun i _ => congrArg (S.w i * ·) (real_inner_comm _ _)

theorem pair_nonneg (F : Ω → H) : 0 ≤ S.pair F F :=
  sum_nonneg fun i _ => mul_nonneg (S.pos i).le real_inner_self_nonneg

theorem pair_sub (F G L : Ω → H) :
    S.pair (F-G) L = S.pair F L - S.pair G L := by
  simp only [pair,Pi.sub_apply,inner_sub_left,mul_sub,sum_sub_distrib]

theorem pair_sub_right (F G L : Ω → H) :
    S.pair F (G-L) = S.pair F G - S.pair F L := by
  simp only [pair,Pi.sub_apply,inner_sub_right,mul_sub,sum_sub_distrib]

theorem pair_sum {ι : Type*} (s : Finset ι) (v : ι → ℝ) (g : ι → Ω → H)
    (F : Ω → H) :
    S.pair (∑ i ∈ s, v i • g i) F = ∑ i ∈ s, v i * S.pair (g i) F := by
  simp only [pair,Finset.sum_apply,Pi.smul_apply,sum_inner,real_inner_smul_left,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem pair_const (v : H) (F : Ω → H) :
    S.pair (fun _ => v) F = ⟪v,S.mean F⟫ := by
  simp only [mean,inner_sum,real_inner_smul_right,pair]

theorem mean_const (v : H) : S.mean (fun _ => v) = v := by
  rw [mean,← sum_smul,S.total,one_smul]

theorem mean_bound (F : Ω → H) : ⟪S.mean F,S.mean F⟫ ≤ S.pair F F := by
  have h := S.pair_nonneg (F - fun _ => S.mean F)
  rw [S.pair_sub,S.pair_sub_right,S.pair_sub_right,
    S.pair_symm F (fun _ => S.mean F),S.pair_const,S.pair_const,S.mean_const] at h
  linarith only [h]

theorem coeff_pair (F : Ω → H) (n : ℕ) : S.coeff F n = S.pair (fun _ => mode n) F :=
  (S.pair_const _ F).symm

theorem coeff_sum (F : Ω → H) (n : ℕ) :
    S.coeff F n = ∑ i, S.w i * ⟪mode n,F i⟫ := S.coeff_pair F n

theorem coeff_sub (F G : Ω → H) (n : ℕ) :
    S.coeff (F-G) n = S.coeff F n - S.coeff G n := by
  simp only [S.coeff_pair,S.pair_sub_right]

theorem block_apply (d : ℕ) (F : Ω → H) (i : I d) :
    S.block d F i = S.coeff F (degree i) := rfl

theorem kept_split (d : ℕ) (F : Ω → H) :
    S.kept d F = ⟪S.block d F,S.block d F⟫ + S.coeff F 0 ^ 2 := by
  simp only [kept,sum_modes,dot,block_apply,sq]

theorem kept_bound (d : ℕ) (F : Ω → H) : S.kept d F ≤ S.pair F F := by
  apply le_trans _ (S.mean_bound F)
  rw [real_inner_self_eq_norm_sq]
  have h := orthonormal.sum_inner_products_le (s := range (d+2)) (S.mean F)
  simpa only [Real.norm_eq_abs,sq_abs] using h

theorem block_bound (d : ℕ) (F : Ω → H) :
    ⟪S.block d F,S.block d F⟫ ≤ S.pair F F := by
  have h := S.kept_bound d F
  rw [S.kept_split] at h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h

theorem kept_limit (F : Ω → H) :
    Tendsto (fun d => S.kept d F) atTop (𝓝 ⟪S.mean F,S.mean F⟫) :=
  (parseval (S.mean F)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)

end Signal
end EntropySecondOrder
