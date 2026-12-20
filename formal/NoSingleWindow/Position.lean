import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-! The injection schedule and legality of shared addresses. Positions here
are zero-based. An interval of M active positions is followed by r idle ones. -/
namespace NoSingleWindow

def slot (M r u : ℕ) := u % (M+r)
def Active (M r u : ℕ) := slot M r u < M

theorem slot_shift {M r u e : ℕ} (hu : Active M r u) (he : e ≤ r) :
    slot M r (u+e) = slot M r u + e := by
  unfold Active slot at hu
  unfold slot
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show e < M+r by omega),
    Nat.mod_eq_of_lt (show u % (M+r) + e < M+r by omega)]

/-- A positive offset of the correction only encounters a column that is
still idle, or one that will not begin until a strictly later block. -/
theorem corrected_later {M r u e : ℕ} (hu : Active M r u)
    (pos : 0 < e) (he : e ≤ r) : slot M r u < slot M r (u+e) := by
  rw [slot_shift hu he]
  omega

theorem same_block {d b c i : ℕ} (h : d*b ≤ i) (h' : i < d*(b+1))
    (g : d*c ≤ i) (g' : i < d*(c+1)) : b = c := by
  rcases lt_trichotomy b c with lt | eq | gt
  · exact False.elim ((not_lt_of_ge (Nat.mul_le_mul_left d lt)) (g.trans_lt h'))
  · exact eq
  · exact False.elim ((not_lt_of_ge (Nat.mul_le_mul_left d gt)) (h.trans_lt g'))

theorem disjoint_injections {M r u v e f : ℕ} (hu : Active M r u)
    (hv : Active M r v) (same : slot M r u = slot M r v)
    (he : e ≤ r) (hf : f ≤ r) (meet : u+e = v+f) : u = v ∧ e = f := by
  have h := congrArg (slot M r) meet
  rw [slot_shift hu he, slot_shift hv hf, same] at h
  omega

theorem disjoint_blocks {N k r u v i j : ℕ}
    (fit : k+r ≤ N) (hu : u < k) (hv : v < k)
    {e f : ℕ} (he : e ≤ r) (hf : f ≤ r)
    (meet : i*N+u+e = j*N+v+f) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · have h := Nat.mul_le_mul_right N (show i+1 ≤ j from lt)
    rw [Nat.succ_mul] at h
    omega
  · exact eq
  · have h := Nat.mul_le_mul_right N (show j+1 ≤ i from gt)
    rw [Nat.succ_mul] at h
    omega

def Injects (M r d u i : ℕ) : Prop :=
  Active M r u ∧ d * slot M r u ≤ i ∧ i < d * (slot M r u + 1)

/-- Every row, column and delay producing a correction is recoverable
from its absolute address. -/
theorem correction_unique {M r d N k u v i j e f : ℕ}
    (fit : k+r ≤ N) (hu : u < k) (hv : v < k)
    (hi : Injects M r d u i) (hj : Injects M r d v j)
    (he : e ≤ r) (hf : f ≤ r) (meet : i*N+u+e = j*N+v+f) :
    i = j ∧ u = v ∧ e = f := by
  have h := disjoint_blocks fit hu hv he hf meet
  subst j
  have same := same_block hi.2.1 hi.2.2 hj.2.1 hj.2.2
  exact ⟨rfl, disjoint_injections hi.1 hj.1 same he hf (by omega)⟩

theorem before_activation {M r d u i e : ℕ} (hi : Injects M r d u i)
    (pos : 0 < e) (he : e ≤ r) : i < d * slot M r (u+e) :=
  hi.2.2.trans_le (Nat.mul_le_mul_left d (corrected_later hi.1 pos he))

/-- Exact count of active positions in an initial segment. -/
def activeCount (M r n : ℕ) :=
  n / (M+r) * M + min (n % (M+r)) M

theorem active_density {M r : ℕ} (pos : 0 < M+r) (n : ℕ) :
    n * M ≤ activeCount M r n * (M+r) := by
  have hi := Nat.mod_lt n pos
  have h : n = n / (M+r) * (M+r) + n % (M+r) := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact (Nat.mod_add_div n (M+r)).symm
  unfold activeCount
  have z := congrArg (fun a : ℕ => a * M) h
  dsimp only at z
  rw [z, Nat.add_mul, Nat.add_mul, mul_right_comm (n / (M+r)) (M+r) M]
  refine Nat.add_le_add_left ?_ _
  rcases le_total (n % (M+r)) M with small | large
  · rw [min_eq_left small]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right M r)
  · rw [min_eq_right large, Nat.mul_comm M]
    exact Nat.mul_le_mul_right _ hi.le

end NoSingleWindow
