import SparseReturns.Exact
import SparseReturns.Witness

/-! # A short list of separated translated residues -/

namespace SparseReturns
noncomputable section

variable {M b i j d m : ℕ} {z : ℝ}

def rep (hi : b*i < M) (hj : b*j < M) (s : Fin b) : Square M :=
  (⟨s.val*i, lt_of_le_of_lt (Nat.mul_le_mul_right i s.isLt.le) hi⟩,
   ⟨s.val*j, lt_of_le_of_lt (Nat.mul_le_mul_right j s.isLt.le) hj⟩)

theorem rep_value (hi : b*i < M) (hj : b*j < M) (s : Fin b) (z : ℝ) :
    value z (rep hi hj s) = Int.fract ((((2^i*3^j:ℕ):ℝ))^s.val * z) := by
  have he : scale (rep hi hj s) = (2^i*3^j)^s.val := by
    simp only [rep, scale, mul_pow, ← pow_mul, mul_comm s.val]
  rw [value, he, Nat.cast_pow]

theorem rep_injective (data : StepData d (2^i*3^j))
    (hm : m ∣ d) (hz : Exact m z)
    (hi : b*i < M) (hj : b*j < M)
    (hb : core d (2^i*3^j) * b ≤ m) :
    Function.Injective (fun s : Fin b => value z (rep hi hj s)) := by
  have hmc := data.cop.of_dvd_left hm
  have h₂ : m.Coprime 2 := hmc.of_dvd_right (by decide)
  have h₃ : m.Coprime 3 := hmc.of_dvd_right (by decide)
  have hc : m.Coprime (2^i*3^j) := (h₂.pow_right _).mul_right (h₃.pow_right _)
  have ht : ∀ s : Fin b, core d (2^i*3^j) * s.val < m := fun s =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left s.isLt data.core_pos) hb
  intro s t he
  simp only [rep_value] at he
  rcases lt_trichotomy s.val t.val with h|h|h
  · exact (data.separate hm hc hz h (ht t) he).elim
  · exact Fin.ext h
  · exact (data.separate hm hc hz h (ht s) he.symm).elim

theorem stride_scaled (i j r : ℕ) :
    stride (r*i) (r*j) = ((2^i*3^j : ℕ):ℝ)^r := by
  unfold stride
  push_cast
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i r, mul_comm j r]

end
end SparseReturns
