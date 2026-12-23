import CutOverlaps.HistoryJetRegular
import CutOverlaps.HistoryJetOrder

/-! Two ways to follow a walk. The approximate polynomial maps
can leave the interval slightly. The actual intermediate states stay
inside it. -/

noncomputable section
open Set Filter Metric Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Recovery
open Jet
local notation "seg" => Icc (0:ℝ) 1

variable {s d D k n : ℕ} {C : Fin s → MarkerChart seg}
    {r M h ε L : ℝ}
variable {p q : Coeff s D} {u v : ℕ → ℝ}

def Follows (C : Fin s → MarkerChart seg) (p : Coeff s D) (u : ℕ → ℝ) (ε : ℝ) :=
  ∀ i : Fin s, |move C D i (u i,p) - u (i.val+1)| ≤ ε

def growth (M : ℝ) (k : ℕ) := (M+2)^k

theorem growth_big (m : 1 ≤ M) (k : ℕ) : 1 ≤ growth M k :=
  one_le_pow₀ (by linarith)

theorem growth_mono (m : 1 ≤ M) (hk : k ≤ s) : growth M k ≤ growth M s :=
  pow_le_pow_right₀ (by linarith) hk

theorem shadow (reg : ∀ i, Regular (move C D i) 0 r M)
    (big : 1 ≤ M) (nn : 0 ≤ ε) (room : growth M s * ε ≤ r)
    (small : ‖p‖ ≤ r) (loc : ∀ j ≤ s, u j ∈ seg) (run : Follows C p u ε)
    (hk : k ≤ s) :
    |flow C D k (u 0,p) - u k| ≤ growth M k * ε := by
  induction k with
  | zero =>
    change |u 0 - u 0| ≤ (M+2)^0 * ε
    simpa using nn
  | succ k ih =>
    have le := Nat.le_of_succ_le hk
    have prev := ih le
    let i : Fin s := ⟨k,hk⟩
    have size := (mul_le_mul_of_nonneg_right (growth_mono big le) nn).trans room
    have h := (reg i).read (loc _ le) (prev.trans size) small small
    rw [sub_self,norm_zero,max_eq_left (abs_nonneg _)] at h
    rw [flow_step hk]
    refine (abs_sub_le _ (move C D i (u i,p)) _).trans ?_
    refine (add_le_add (h.trans (mul_le_mul_of_nonneg_left prev (reg i).nn))
      (run i)).trans ?_
    have pay := le_mul_of_one_le_left nn (growth_big big k)
    unfold growth at *
    rw [pow_succ]
    linarith only [pay,nn]

theorem compare (reg : ∀ i, Regular (move C D i) 0 r M)
    (big : 1 ≤ M) (nn : 0 ≤ ε) (small : ‖p‖ ≤ r) (small' : ‖q‖ ≤ r)
    (loc : ∀ j ≤ s, u j ∈ seg) (loc' : ∀ j ≤ s, v j ∈ seg)
    (run : Follows C p u ε) (run' : Follows C q v ε) (start : u 0 = v 0)
    (hk : k ≤ s) :
    |u k - v k| ≤ growth M k * (ε + ‖p-q‖) := by
  induction k with
  | zero =>
    rw [start,sub_self,abs_zero]
    exact mul_nonneg (zero_le_one.trans (growth_big big _)) (by positivity)
  | succ k ih =>
    have le := Nat.le_of_succ_le hk
    let i : Fin s := ⟨k,hk⟩
    have e := (reg i).lip 0 le_rfl (v k,q) (inside (loc' k le) small')
      (u k,p) (inside (loc k le) small)
    change ‖move C D i (u k,p) - move C D i (v k,q)‖ ≤
      M * max ‖u k-v k‖ ‖p-q‖ at e
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at e
    have pay := le_mul_of_one_le_left (show 0 ≤ ε + ‖p-q‖ by positivity) (growth_big big k)
    have more := (le_add_of_nonneg_left nn : ‖p-q‖ ≤ ε + ‖p-q‖).trans pay
    have step := e.trans (mul_le_mul_of_nonneg_left (max_le (ih le) more) (reg i).nn)
    have er := run i
    rw [abs_sub_comm] at er
    refine (abs_sub_le _ (move C D i (u k,p)) _).trans ?_
    refine (add_le_add er ((abs_sub_le _ (move C D i (v k,q)) _).trans
      (add_le_add step (run' i)))).trans ?_
    unfold growth at *
    rw [pow_succ]
    linarith only [pay,norm_nonneg (p-q)]

end CutOverlaps.History.Recovery
