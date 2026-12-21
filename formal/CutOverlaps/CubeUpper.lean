import CutOverlaps.WaveData

/-! Multiplication across coordinates bounds the mass under any
translate of the kernel, including in singular directions. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

variable {K E : Type*} [Fintype K] {m M : ℕ} {p : Fin m → Law E}
variable {V : Terms p K} {σ : K → ℝ}

theorem translated (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (u v : Cube K M) (z : K → ℝ) :
    ∑ x, atoms p x * (wave (arg (freq u-freq v) (packetSum V x-z))).re ≤
      ∏ j, heat (σ j) (freq u j-freq v j) := by
  set t := freq u-freq v
  have c : ∑ x, atoms p x * (wave (arg t (packetSum V x-z))).re =
      (char (atoms p) (fun x => arg t (packetSum V x)) * conj (wave (arg t z))).re := by
    simp only [char,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show arg t (packetSum V x-z) = arg t (packetSum V x) - arg t z from by
      simp only [arg,Pi.sub_apply,mul_sub,sum_sub_distrib],wave_sub,
      mul_assoc,Complex.re_ofReal_mul]
  rw [c]
  apply le_trans (Complex.re_le_norm _)
  rw [norm_mul,RCLike.norm_conj,unit,mul_one]
  exact char_product hc hs hd u v

theorem product_gaussian (M : ℕ) (σ : K → ℝ) :
    ∑ u : Cube K M, ∑ v : Cube K M,
      ∏ j, heat (σ j) (freq u j-freq v j) = ∏ j, gaussian M (σ j) := by
  unfold gaussian freq
  rw [Fintype.prod_sum (fun j (a : Fin M) =>
    ∑ b : Fin M, heat (σ j) ((a.val:ℝ)-b.val))]
  refine sum_congr rfl fun u _ => ?_
  exact (Fintype.prod_sum (fun j (b : Fin M) =>
    heat (σ j) (((u j).val:ℝ)-b.val))).symm

theorem upper_kernel (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (z : K → ℝ) :
    ∑ x, atoms p x * kernel M (packetSum V x-z) ≤
      ∏ j, gaussian M (σ j) := by
  simp only [kernel_expand,mul_sum]
  rw [sum_comm,←product_gaussian]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun v _ => translated hc hs hd u v z

def bins (M : ℕ) (σ : K → ℝ) := ∏ j, (1+M*σ j)

theorem upper (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (hσ : ∀ j, 0 ≤ σ j) (h₂ : ∀ j, σ j ≤ 2) (z : K → ℝ) :
    (∑ x, atoms p x * kernel M (packetSum V x-z)) * bins M σ ≤
      (11*(M:ℝ)^2)^Fintype.card K := by
  have pos (j : K) : 0 ≤ 1+M*σ j := by have := hσ j; positivity
  have hn (j : K) : 0 ≤ gaussian M (σ j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le
  apply le_trans (mul_le_mul_of_nonneg_right (upper_kernel hc hs hd z)
    (prod_nonneg fun j _ => pos j))
  rw [←prod_mul_distrib,←card_univ,←prod_const]
  exact prod_le_prod (fun j _ => mul_nonneg (hn j) (pos j))
    fun j _ => gaussian_bound (hσ j) (h₂ j) M

end CutOverlaps.Dictionary.Packet
