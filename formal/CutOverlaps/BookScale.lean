import CutOverlaps.BookOverlap

/-! Choose the number of samples first, then the
tolerance and the minimum permitted length. -/

noncomputable section
open Filter
namespace CutOverlaps.Dictionary

theorem copies {B ε : ℝ} (big : 1 ≤ B) (fee : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ B*(Real.log (m+1)/Real.log 2) ≤ ε*m/4 := by
  have two := log_two_pos
  have pb := zero_lt_one.trans_le big
  obtain ⟨k,large⟩ := exists_nat_gt (8*B / (ε*Real.log 2))
  have enough := (div_lt_iff₀ (mul_pos fee two)).mp large
  have pos : 0 < k := by
    exact_mod_cast lt_trans (by positivity : 0 < 8*B / (ε*Real.log 2)) large
  refine ⟨k*k+2*k,by positivity,?_⟩
  have le := Real.log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)+1)
  push_cast
  rw [show (k:ℝ)*k+2*k+1 = (k+1)^2 by ring,Real.log_pow,Nat.cast_ofNat]
  rw [←mul_div_assoc,div_le_iff₀ two]
  nlinarith only [mul_le_mul_of_nonneg_left le pb.le,
    mul_le_mul_of_nonneg_right enough.le (Nat.cast_nonneg k),
    show 0 ≤ ε*k*Real.log 2 by positivity]

variable {E : Type*} [AddCommMonoid E]

structure Scale (g : Gauge E) (B ε : ℝ) where
  big : 1 ≤ B
  fee : 0 < ε
  m : ℕ
  pos : 0 < m
  cheap : B*(Real.log (m+1)/Real.log 2) ≤ ε*m/4
  q : ℝ
  small : 0 < q
  margin : g.C m * (m*(m*(4*q*(g.K*B)))) ≤ ε*m/4

namespace Scale
variable {g : Gauge E} {B ε : ℝ}

theorem choose (g : Gauge E) (big : 1 ≤ B) (fee : 0 < ε) :
    Nonempty (Scale g B ε) := by
  obtain ⟨m,pos,h⟩ := copies big fee
  have pc := zero_lt_one.trans_le (g.cost m)
  have pk := zero_lt_one.trans_le g.large
  have pb := zero_lt_one.trans_le big
  let q := ε / (16*g.C m*m*g.K*B)
  refine ⟨⟨big,fee,m,pos,h,q,by unfold q; positivity,le_of_eq ?_⟩⟩
  unfold q
  field_simp
  ring

def W (_s : Scale g B ε) := g.K*B

def delta (s : Scale g B ε) := s.q^2*s.W

theorem one (s : Scale g B ε) : 1 ≤ s.W := one_le_mul_of_one_le_of_one_le g.large s.big

theorem positive (s : Scale g B ε) : 0 < s.delta :=
  mul_pos (pow_pos s.small _) (zero_lt_one.trans_le s.one)

theorem eventual (s : Scale g B ε) :
    ∀ᶠ n : ℕ in atTop, g.C s.m ≤ ε*s.m*n/4 := by
  have pos : 0 < ε*s.m := mul_pos s.fee (Nat.cast_pos.mpr s.pos)
  obtain ⟨N,large⟩ := exists_nat_gt (4*g.C s.m / (ε*s.m))
  filter_upwards [eventually_ge_atTop N] with n hn
  have enough := (div_lt_iff₀ pos).mp (large.trans_le (Nat.cast_le.mpr hn))
  linarith only [enough]

end Scale
end CutOverlaps.Dictionary
