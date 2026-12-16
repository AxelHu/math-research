import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! A small specialization detecting the residual line equation in characteristic 17. -/

namespace SidonSextics
namespace Witness
abbrev K := ZMod 17

/-- The signed moments for slopes (4,5,7,7), and either orientation of each pair. -/
def moment (u v : K) (j k : ℕ) : K :=
  4^j * (7*u)^(j-k) + 5^j * (12*u)^(j-k) - 7^j * v^(j-k) - 7^j * (-v)^(j-k)

/-- The coefficients of the normalized residual at degrees 3,2,1 and 0. -/
def residual (u v a b c : K) : Prop :=
  20 * moment u v 6 3 + a * moment u v 3 3 = 0 ∧
  15 * moment u v 6 2 + 3*a*moment u v 3 2 + b*moment u v 2 2 = 0 ∧
  6 * moment u v 6 1 + 3*a*moment u v 3 1 + 2*b*moment u v 2 1 +
    c*moment u v 1 1 = 0 ∧
  moment u v 6 0 + a*moment u v 3 0 + b*moment u v 2 0 + c*moment u v 1 0 = 5

instance residualDecidable (u v a b c : K) : Decidable (residual u v a b c) := by
  unfold residual
  infer_instance

theorem slopes :
    (4 : K)^6 + 5^6 = 1 ∧ (7 : K)^6 + 7^6 = 1 ∧
    (7 : K) * 4^3 = 5^3 ∧ (12 : K)*5^3 = -(4 : K)^3 ∧
    (4*5*7 : K) ≠ 0 ∧ moment 1 1 3 3 = 13 ∧ moment 1 1 2 2 = 11 ∧
    moment 1 1 1 1 = 12 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem line_witness :
    residual 1 1 10 9 16 ∧ residual 1 (-1) 10 9 16 ∧
    residual (-1) 1 (-10) 9 (-16) ∧ residual (-1) (-1) (-10) 9 (-16) := by
  decide

end Witness
end SidonSextics
