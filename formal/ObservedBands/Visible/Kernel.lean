import ObservedBands.Visible.Roots

/-! A positive partition of unity by finite Fourier polynomials.
The weighted squared chord error is bounded by 4/N. -/

noncomputable section
namespace Visible
open Finset Complex
open scoped ComplexConjugate

variable {N : ℕ}

def raw (z : ℂ) (k : Fin N) := ∑ i : Fin N, z^(i:ℕ)*wave i k
def coefficient (z : ℂ) (k : Fin N) := raw z k/(N:ℂ)
def mass (z : ℂ) (k : Fin N) := ‖coefficient z k‖^2
def node (k : Fin N) := conj (mode k)
def error (z : ℂ) (k : Fin N) := ‖z-node k‖^2

theorem mass_nonnegative (z : ℂ) (k : Fin N) : 0≤mass z k := sq_nonneg _

theorem row_inner (a : Fin N → ℂ) (i : Fin N) :
    ∑ k : Fin N, wave i k*conj (∑ j : Fin N, a j*wave j k) = conj (a i)*N := by
  simp only [map_sum,map_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j : Fin N, conj (a j)*(∑ k : Fin N, wave i k*conj (wave j k)) := by
      exact sum_congr rfl fun j _ => by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ = _ := by simp [orthogonal_modes]

theorem parseval {z : ℂ} (hz : ‖z‖=1) :
    ∑ k : Fin N, raw z k*conj (raw z k) = (N:ℂ)^2 := by
  unfold raw
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  have h (i : Fin N) : ∑ k : Fin N, z^(i:ℕ) *
      (wave i k * conj (∑ j : Fin N, z^(j:ℕ)*wave j k)) = N := by
    rw [←mul_sum, row_inner (fun j : Fin N => z^(j:ℕ)),←mul_assoc,
      unit_conj (by rw [norm_pow,hz,one_pow]),one_mul]
  simp_rw [h]
  simp [sq]

theorem mass_one (hN : 0<N) {z : ℂ} (hz : ‖z‖=1) :
    ∑ k : Fin N, mass z k=1 := by
  apply Complex.ofReal_injective
  have he (k : Fin N) : (↑(mass z k):ℂ)=raw z k*conj (raw z k)/(N:ℂ)^2 := by
    rw [mass,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,coefficient,map_div₀,
      map_natCast,div_mul_div_comm,sq]
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [←sum_div,parseval hz,div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')),ofReal_one]

theorem chord_identity (z : ℂ) (k : Fin N) :
    raw z k*(z*mode k-1)=(z*mode k)^N-1 := by
  have h (i : Fin N) : z^(i:ℕ)*wave i k=(z*mode k)^(i:ℕ) := by
    rw [wave_flip,wave,mul_pow]
  unfold raw
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => (z*mode k)^i),geom_sum_mul]

theorem chord_bound {z : ℂ} (hz : ‖z‖=1) (k : Fin N) :
    mass z k * error z k ≤ (2/(N:ℝ))^2 := by
  have he : ‖z-node k‖=‖z*mode k-1‖ := by
    calc
      _ = ‖(z-node k)*mode k‖ := by rw [norm_mul,mode_norm,mul_one]
      _ = _ := by rw [sub_mul,node,mul_comm (conj _),unit_conj (mode_norm k)]
  rw [mass,error,he,←mul_pow,←norm_mul,coefficient,div_mul_eq_mul_div,
    chord_identity,norm_div,Complex.norm_natCast]
  have ht := norm_sub_le ((z*mode k)^N) (1:ℂ)
  rw [norm_pow,norm_mul,hz,mode_norm,mul_one,one_pow,norm_one,one_add_one_eq_two] at ht
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht (by positivity)) _

theorem mean_square (hN : 0<N) {z : ℂ} (hz : ‖z‖=1) :
    ∑ k : Fin N, mass z k * error z k ≤ 4/(N:ℝ) := by
  refine (sum_le_sum fun i _ => chord_bound hz i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  norm_num

end Visible
