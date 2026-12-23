import CutOverlaps.HistoryJetTrim
import CutOverlaps.HistoryJetObserve

/-! Taylor terms above the marker degree enter only through
their small jet contribution. The order of spatial recovery can
therefore be chosen before fixing the final Taylor degree. -/

noncomputable section
open Set Filter Metric Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Recovery
open Jet
local notation "seg" => Icc (0:ℝ) 1

variable {s d D k n : ℕ} {C : Fin s → MarkerChart seg}
    {r M h ε L : ℝ}
variable {p q : Coeff s D}

def Detects (C : Fin s → MarkerChart seg) (d n : ℕ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ seg, ∀ p q : Coeff s d, ‖p‖ < L → ‖q‖ < L →
    ∀ ε : ℝ, (∀ j ≤ n,
      ‖iteratedDeriv j (fun t => flow C d s (t,q)) x -
       iteratedDeriv j (fun t => flow C d s (t,p)) x‖ ≤ ε) →
      ‖q - p‖ ≤ ε / L

theorem full_norm (hd : d ≤ D) (pos : 0 ≤ h) (a : High d p h) (b : High d q h) :
    ‖q-p‖ ≤ 2*h + ‖restrict hd q - restrict hd p‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro z
  by_cases lo : z.2.val ≤ d
  · let j : Fin (d+1) := ⟨z.2.val,Nat.lt_succ_of_le lo⟩
    have e : (q-p) z = (restrict hd q - restrict hd p) (z.1,j) := rfl
    rw [e]
    exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (by positivity))
  rw [Pi.sub_apply]
  refine (norm_sub_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _)))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact add_le_add (b _ (not_le.mp lo)) (a _ (not_le.mp lo))

def loss (n : ℕ) (M L : ℝ) := 2 + (2*M + 3^n * (2*M)) / L

theorem identify (hd : d ≤ D) (id : Detects C d n L)
    (reg : Regular (flow C D s) (n+1) r M) (lt : r < L)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r)
    {a b : ℝ} (pos : 0 < h) (unit : h ≤ 1) (room : a + n*h ≤ b)
    (sub : Icc a b ⊆ seg)
    (close : ∀ t ∈ Icc a b, |flow C D s (t,q) - flow C D s (t,p)| ≤ 2*h^(2^n))
    (u : High d p h) (v : High d q h) :
    ‖q-p‖ ≤ loss n M L * h := by
  have ab : a ≤ b := (le_add_of_nonneg_right (by positivity)).trans room
  have ha := sub (left_mem_Icc.mpr ab)
  have same := observe reg hp hq pos unit room sub close
  let J (z : Coeff s D) (j : ℕ) := iteratedDeriv j (fun t => flow C D s (t,z)) a
  let B (z : Coeff s D) (j : ℕ) :=
    iteratedDeriv j (fun t => flow C d s (t,restrict hd z)) a
  have trim_bound (z : Coeff s D) (hz : ‖z‖ ≤ r) (high : High d z h) (j : ℕ) (hj : j ≤ n) :
      |J z j - B z j| ≤ M * h := by
    have e := reg.change_jet ((trim_norm d z).trans hz) hz ha (hj.trans (Nat.le_succ _))
    simp only [flow,trim_product hd] at e
    exact e.trans (mul_le_mul_of_nonneg_left (remove _ pos.le high) reg.nn)
  let e := (2*M + 3^n * (2*M))*h
  refine (full_norm hd pos.le u v).trans ?_
  have low : ‖restrict hd q - restrict hd p‖ ≤ e / L := by
    refine id.2 _ ha _ _ (((restrict_norm hd p).trans hp).trans_lt lt)
      (((restrict_norm hd q).trans hq).trans_lt lt) e ?_
    intro j hj
    rw [Real.norm_eq_abs]
    change |B q j - B p j| ≤ e
    have q' := trim_bound q hq v j hj
    rw [abs_sub_comm] at q'
    refine (abs_sub_le _ (J q j) _).trans ?_
    refine (add_le_add q' ((abs_sub_le _ (J p j) _).trans
      (add_le_add (same j hj) (trim_bound p hp u j hj)))).trans_eq ?_
    unfold e
    ring
  refine (add_le_add le_rfl low).trans_eq ?_
  unfold e loss
  ring

end CutOverlaps.History.Recovery
