import CutOverlaps.PastKraft

/-! The genuine word surprise is compared to the accumulated
short-word bills. Both slopes are almost sure, even for dependent
spellings. No independence of consecutive blocks is assumed. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Components Finset
variable {A : Type*} {a : ℕ} (g : Word A a → ℝ)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)

open Topology
def averagePrice := ∑ w, wordProb p w * g w

theorem block_expense (ha : 0 < a) (nn : ∀ w, 0 ≤ g w) {d : ℝ}
    (hi : averagePrice g p < d) :
    ∀ᵐ x ∂p.law, ∀ᶠ m : ℕ in atTop, bill g m x ≤ m*d := by
  let f (x : Path A) := g (block 0 a x)
  have dep : Depends a f := fun _ _ h => congrArg g h
  have measurable : Measurable f := (measurable_of_countable g).comp (measurable_block _ _)
  have erg := p.ergodic (b := a) (by omega)
  have mean : (∫ x, f x ∂p.law) < d := (word_mean p g).trans_lt hi
  have eq (m : ℕ) (x : Path A) : Drift.total (shift a) f m x = bill g m x := by
    unfold Drift.total bill
    refine sum_congr rfl fun i _ => ?_
    rw [shift_iterate]
    refine congrArg g ?_
    funext j
    simp [shift,block,add_comm]
  simpa only [eq] using
    Drift.point_upper erg measurable (dep.integrable p.law) (fun _ => nn _) mean

theorem batch_limit {F : ℕ → ℝ} {z : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 z)) :
    Tendsto (fun m : ℕ => F (m*a) / m) atTop (𝓝 (a*z)) := by
  have large : Tendsto (fun m : ℕ => m*a) atTop atTop :=
    tendsto_atTop.2 fun t =>
      (eventually_ge_atTop t).mono (fun m hm => hm.trans (Nat.le_mul_of_pos_right _ ha))
  have p : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  apply ((h.comp large).const_mul (a:ℝ)).congr
  intro m
  simp only [Function.comp_apply,Nat.cast_mul]
  by_cases hm : (m:ℝ) = 0
  · simp [hm]
  field_simp

theorem typical_discount (ha : 0 < a) (nn : ∀ w, 0 ≤ g w) {z : ℝ}
    (saving : z + averagePrice g p < a*Information.sourceRate p) :
    ∀ᵐ x ∂p.law, ∀ᶠ m : ℕ in atTop, z*m + bill g m x ≤ information p (m*a) x := by
  obtain ⟨d,lo,hi⟩ := exists_between
    (show averagePrice g p < a*Information.sourceRate p - z by linarith only [saving])
  filter_upwards [Information.spelling p,block_expense g p ha nn lo] with x h hx
  have lim := batch_limit (F := fun i => information p i x) ha h
  filter_upwards [lim.eventually_const_lt (show z+d < _ by linarith only [hi]),
    eventually_gt_atTop 0,hx] with m info pm cost
  have q := (lt_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast pm)).mp info
  linarith only [q,cost]

end CutOverlaps.Dictionary.Past
