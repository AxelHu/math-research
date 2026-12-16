import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
Contact arithmetic in degree 2p−1, the ten tangency counts modulo
19, and the residual star bound. Geometry, lattice enumeration and
the complete-intersection sieve are not formalized here.
-/

namespace SepticSections

theorem totals (p e T Z : ℤ) (hp : 7 ≤ p) (hT : 5 ≤ T) (hT' : T ≤ 6)
    (hz : 0 ≤ Z) (hz' : Z ≤ 1)
    (hd : 2*p-1 = (p-3)*e+T+Z) :
    e = 2 ∧ T = 5 ∧ Z = 0 := by
  have hh : 2 ≤ e := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show e ≤ 1 by omega) (show 0 ≤ p-3 by omega)]
  have he : e ≤ 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ e by omega) (show 0 ≤ p-3 by omega)]
  have eq : e = 2 := by omega
  subst e
  omega

/-- Contact bound off the septic. -/
theorem ordinary_bound (p u : ℤ) (hp : 8 ≤ p) (row : (p-3)*u ≤ 2*p-2) :
    u ≤ 2 := by
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ u by omega) (show 0 ≤ p-3 by omega)]

/-- Arguments u,v,w are ordinary contacts, and a,b,c are the three
oriented differences of the paired contacts from 2H−L₁. -/
theorem septic_ordinary (u v w a b c sq : ℤ)
    (ha : -2 ≤ a) (hb : -2 ≤ b)
    (hv : v ≤ 2) (hw : w ≤ 2)
    (sum : u+v+w=6)
    (r1 : a+b = -4*(u-2)) (r2 : -a+c = -4*(v-2)) (r3 : -b-c = -4*(w-2))
    (hs : -7*sq = 6*(a^2+b^2+c^2+4*((u-2)^2+(v-2)^2+(w-2)^2))) :
    u=2 ∧ v=2 ∧ w=2 := by
  have each : (u=2 ∧ v=2 ∧ w=2) ∨
      (u=3 ∧ v=1 ∧ w=2 ∧ a= -2 ∧ b= -2 ∧ c=2) ∨
      (u=3 ∧ v=2 ∧ w=1 ∧ a= -2 ∧ b= -2 ∧ c= -2) := by omega
  rcases each with h|h|h
  · exact h
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    norm_num at hs
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    norm_num at hs
    omega

theorem paired_rigidity (p a b c sq : ℤ) (hp : 7 ≤ p)
    (ha : a ≤ 1) (hb : b ≤ 1) (r1 : a+b=0) (r2 : -a+c=0)
    (hs : -p*sq = (p-1)*(a^2+b^2+c^2)) : a=0 ∧ b=0 ∧ c=0 := by
  have h1 : -1 ≤ a := by omega
  have h2 : b = -a := by omega
  have h3 : c = a := by omega
  subst b; subst c
  have h4 : -(p*sq) = (p-1)*3 → False := by
    intro h
    by_cases h' : sq ≤ -3
    · nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ p by omega)]
    · nlinarith [mul_le_mul_of_nonneg_left (show -2 ≤ sq by omega) (show 0 ≤ p by omega)]
  interval_cases a <;> norm_num at hs ⊢ <;> exact h4 hs

def roots : List ℕ := [1,7,8,11,12,18]
def nodes (a b c : ℕ) : ℕ :=
  (roots.flatMap fun x => roots.flatMap fun y =>
    roots.filter fun z => (1+a*x+b*y+c*z)%19 == 0).length

theorem roots_list :
    (List.range 19).filter (fun x => x^6%19 == 1) = roots := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem node_counts :
    [nodes 1 1 1,nodes 1 1 2,nodes 1 1 4,nodes 1 2 2,nodes 1 2 4,
     nodes 1 4 4,nodes 2 2 2,nodes 2 2 4,nodes 2 4 4,nodes 4 4 4]
        = [15,10,9,14,11,14,9,11,11,10] := by decide

theorem nodal_defect (δ r g : ℤ) (hr : 1 ≤ r) (h : δ ≤ 15)
    (extra : δ = 15 → 2 ≤ r) (genus : g = 15-δ+r-1) :
    0 < g := by omega

theorem line_bound (a d i : ℤ) (hi : 0 ≤ i)
    (bound : i ≤ d-5*a) (hd : d ≤ 13) :
    a ≤ 2 := by omega

theorem star_bound (a b c d e f : ℤ)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2)
    (hd : d ≤ 2) (he : e ≤ 2) (hf : f ≤ 2) :
    a+b+c+d+e+f < 13 := by omega

end SepticSections
