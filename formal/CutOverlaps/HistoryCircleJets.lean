import CutOverlaps.HistoryCircleRegular
import CutOverlaps.HistoryCircleFollow
import Mathlib.Analysis.Complex.Liouville

/-! Direct Cauchy recovery on a disk in the starting image.
The cost is the radius raised to the jet order. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M h ε L : ℝ}

variable {p q : Coeff s D}

theorem recover {a : ℂ} {R : ℝ} {f g : ℂ → ℂ}
    (pos : 0 < R) (unit : R ≤ 1) (nn : 0 ≤ h)
    (hf : AnalyticOnNhd ℂ f (closedBall a R)) (hg : AnalyticOnNhd ℂ g (closedBall a R))
    (small : ∀ z ∈ closedBall a R, ‖f z - g z‖ ≤ 2 * (h * R^n))
    (j : ℕ) (hj : j ≤ n) :
    ‖iteratedDeriv j f a - iteratedDeriv j g a‖ ≤ 2 * (n.factorial:ℝ) * h := by
  have ha : a ∈ closedBall a R := mem_closedBall_self pos.le
  rw [←iteratedDeriv_sub (hf a ha).contDiffAt (hg a ha).contDiffAt]
  have diff : DiffContOnCl ℂ (f - g) (ball a R) :=
    (hf.differentiableOn.sub hg.differentiableOn).diffContOnCl_ball (Subset.refl _)
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j pos diff
    (fun z hz => small z (sphere_subset_closedBall hz))).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have le : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  refine (mul_le_mul le
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le unit hj) nn)
      (show (0:ℝ) ≤ 2 by norm_num)) (by positivity) (by positivity)).trans_eq ?_
  ring

def loss (n : ℕ) (M L : ℝ) := 2 + (2*M + 2*(n.factorial:ℝ)) / L

theorem identify (hd : d ≤ D) (id : Detects C d n L)
    (reg : Regular I (flow C D s) (n+1) r M) (lt : r < L)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r)
    {a : ℂ} {R : ℝ} (pos : 0 < h) (pr : 0 < R) (unit : R ≤ 1)
    (sub : closedBall a R ⊆ I)
    (close : ∀ t ∈ closedBall a R, ‖flow C D s (t,q) - flow C D s (t,p)‖ ≤ 2*(h*R^n))
    (u : High d p h) (v : High d q h) :
    ‖q-p‖ ≤ loss n M L * h := by
  have ha := sub (mem_closedBall_self pr.le)
  have same := recover pr unit pos.le ((reg.spatial hq).mono sub) ((reg.spatial hp).mono sub) close
  let J (z : Coeff s D) (j : ℕ) := iteratedDeriv j (fun t => flow C D s (t,z)) a
  let B (z : Coeff s D) (j : ℕ) :=
    iteratedDeriv j (fun t => flow C d s (t,restrict hd z)) a
  have trim_bound (z : Coeff s D) (hz : ‖z‖ ≤ r) (high : High d z h) (j : ℕ) (hj : j ≤ n) :
      ‖J z j - B z j‖ ≤ M * h := by
    have e := reg.change_jet ((trim_norm d z).trans hz) hz ha (hj.trans (Nat.le_succ _))
    simp only [flow,trim_product hd] at e
    exact e.trans (mul_le_mul_of_nonneg_left (remove _ pos.le high) reg.nn)
  let e := (2*M + 2*(n.factorial:ℝ))*h
  refine (full_norm hd pos.le u v).trans ?_
  have low : ‖restrict hd q - restrict hd p‖ ≤ e / L := by
    refine id.2 _ ha _ _ (((restrict_norm hd p).trans hp).trans_lt lt)
      (((restrict_norm hd q).trans hq).trans_lt lt) e ?_
    intro j hj
    change ‖B q j - B p j‖ ≤ e
    have q' := trim_bound q hq v j hj
    rw [norm_sub_rev] at q'
    refine (triangle _ (J q j) _).trans ?_
    refine (add_le_add q' ((triangle _ (J p j) _).trans
      (add_le_add (same j hj) (trim_bound p hp u j hj)))).trans_eq ?_
    unfold e
    ring
  refine (add_le_add le_rfl low).trans_eq ?_
  unfold e loss
  ring


end CutOverlaps.History.Circle
