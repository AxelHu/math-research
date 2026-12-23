import CutOverlaps.HistoryCircleRegular
import CutOverlaps.HistoryCircleOrder
import CutOverlaps.HistoryJetFollow

/-! A trajectory of actual points can be followed by the
polynomial marker product, even near the boundary of the test set. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M h ε L : ℝ}

open Recovery (growth growth_mono growth_big)

theorem triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

variable {p q : Coeff s D} {u v : ℕ → ℂ}

def Follows (C : Fin s → MarkerChart I) (p : Coeff s D) (u : ℕ → ℂ) (ε : ℝ) :=
  ∀ i : Fin s, ‖move C D i (u i,p) - u (i.val+1)‖ ≤ ε

theorem shadow (reg : ∀ i, Regular I (move C D i) 0 r M)
    (big : 1 ≤ M) (nn : 0 ≤ ε) (room : growth M s * ε ≤ r)
    (small : ‖p‖ ≤ r) (loc : ∀ j ≤ s, u j ∈ I) (run : Follows C p u ε)
    (hk : k ≤ s) :
    ‖flow C D k (u 0,p) - u k‖ ≤ growth M k * ε := by
  induction k with
  | zero =>
    change ‖u 0 - u 0‖ ≤ (M+2)^0 * ε
    simpa using nn
  | succ k ih =>
    have le := Nat.le_of_succ_le hk
    have prev := ih le
    let i : Fin s := ⟨k,hk⟩
    have size := (mul_le_mul_of_nonneg_right (growth_mono big le) nn).trans room
    have h := (reg i).read (loc _ le) (prev.trans size) small small
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)] at h
    rw [flow_step hk]
    refine (triangle _ (move C D i (u i,p)) _).trans ?_
    refine (add_le_add (h.trans (mul_le_mul_of_nonneg_left prev (reg i).nn))
      (run i)).trans ?_
    have pay := le_mul_of_one_le_left nn (growth_big big k)
    unfold growth at *
    rw [pow_succ]
    linarith only [pay,nn]

theorem compare (reg : ∀ i, Regular I (move C D i) 0 r M)
    (big : 1 ≤ M) (nn : 0 ≤ ε) (small : ‖p‖ ≤ r) (small' : ‖q‖ ≤ r)
    (loc : ∀ j ≤ s, u j ∈ I) (loc' : ∀ j ≤ s, v j ∈ I)
    (run : Follows C p u ε) (run' : Follows C q v ε) (start : u 0 = v 0)
    (hk : k ≤ s) :
    ‖u k - v k‖ ≤ growth M k * (ε + ‖p-q‖) := by
  induction k with
  | zero =>
    rw [start,sub_self,norm_zero]
    exact mul_nonneg (zero_le_one.trans (growth_big big _)) (by positivity)
  | succ k ih =>
    have le := Nat.le_of_succ_le hk
    let i : Fin s := ⟨k,hk⟩
    have e := (reg i).lip 0 le_rfl (v k,q) (inside (loc' k le) small')
      (u k,p) (inside (loc k le) small)
    change ‖move C D i (u k,p) - move C D i (v k,q)‖ ≤
      M * max ‖u k-v k‖ ‖p-q‖ at e
    have pay := le_mul_of_one_le_left (show 0 ≤ ε + ‖p-q‖ by positivity) (growth_big big k)
    have more := (le_add_of_nonneg_left nn : ‖p-q‖ ≤ ε + ‖p-q‖).trans pay
    have step := e.trans (mul_le_mul_of_nonneg_left (max_le (ih le) more) (reg i).nn)
    have er := run i
    rw [norm_sub_rev] at er
    refine (triangle _ (move C D i (u k,p)) _).trans ?_
    refine (add_le_add er ((triangle _ (move C D i (v k,q)) _).trans
      (add_le_add step (run' i)))).trans ?_
    unfold growth at *
    rw [pow_succ]
    linarith only [pay,norm_nonneg (p-q)]


end CutOverlaps.History.Circle
