import CutOverlaps.WaveCube

/-! Frequency estimates for a product of finite laws in diagonal
coordinates. Atoms refer to the actual product measure on draws. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

variable {K E : Type*} [Fintype K] {m M : ℕ} {p : Fin m → Law E}

abbrev Terms (p : Fin m → Law E) (K : Type*) := ∀ i, Fin (p i).size → K → ℝ

def packetSum (V : Terms p K) (x : Samples p) : K → ℝ :=
  ∑ i, V i (x i)

def projected (V : Terms p K) (t : K → ℝ) (i : Fin m) (a : Fin (p i).size) :=
  arg t (V i a)

def centred (V : Terms p K) :=
  ∀ t i, ∑ a, (p i).weight a * projected V t i a = 0

def small (V : Terms p K) (M : ℕ) :=
  ∀ (u v : Cube K M) i a b,
    |projected V (freq u-freq v) i a - projected V (freq u-freq v) i b| ≤ 1

def diagonal (V : Terms p K) (σ : K → ℝ) :=
  ∀ t : K → ℝ, ∑ i, second (p i).weight (projected V t i) =
    ∑ j, (σ j*t j)^2

def atoms (p : Fin m → Law E) (x : Samples p) := (Narrow.copies p).real {x}

theorem spread (V : Terms p K) (t : K → ℝ) (x : Samples p) :
    arg t (packetSum V x) = ∑ i, projected V t i (x i) := by
  simp only [packetSum,projected,arg,sum_apply,mul_sum]
  rw [sum_comm]

theorem factor (V : Terms p K) (t : K → ℝ) :
    char (atoms p) (fun x => arg t (packetSum V x)) =
      ∏ i, char (p i).weight (projected V t i) := by
  unfold char
  rw [Fintype.prod_sum (fun i a => ((p i).weight a : ℂ)*wave (projected V t i a))]
  refine sum_congr rfl fun x _ => ?_
  simp only [atoms,Narrow.atom,Complex.ofReal_prod,spread,wave_sum,prod_mul_distrib]

theorem char_product {V : Terms p K} {σ : K → ℝ}
    (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (u v : Cube K M) :
    ‖char (atoms p) (fun x => arg (freq u-freq v) (packetSum V x))‖ ≤
      ∏ j, heat (σ j) (freq u j - freq v j) := by
  set t := freq u-freq v
  rw [factor,norm_prod]
  calc
    _ ≤ ∏ i, Real.exp (-second (p i).weight (projected V t i)/4) := by
      refine prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
      exact char_bound _ _ (fun a => ((p i).positive a).le) (p i).one
        (hc t i) (hs u v i)
    _ = _ := by
      simp only [heat,←Real.exp_sum,←sum_div,sum_neg_distrib,hd t,neg_div]
      congr 2
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [show t j = freq u j-freq v j from rfl]
      ring

end CutOverlaps.Dictionary.Packet
