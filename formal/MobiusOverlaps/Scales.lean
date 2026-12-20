import MobiusOverlaps.IntrinsicAxis

/-! A word has an exact conformal scale on the entire unit ball.
On the invariant attractor both its location and its scale depend
only on the digit spelling. The supremum is over the real attractor. -/

noncomputable section
open Set Function
namespace MobiusOverlaps.Example

abbrev run := compose step

def scale : List Letter → Point → ℝ
  | [], _ => 1
  | a :: w, x => factor a.1 (run w x) * scale w x

theorem run_unit (w : List Letter) {x : Point} (hx : x ∈ unit) : run w x ∈ unit := by
  induction w with
  | nil => exact hx
  | cons a w ih => exact step_unit a ih

theorem action_run (w : List Letter) {x : Point} (hx : x ∈ unit) :
    action w (some x) = some (run w x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change letter a (action w (some x)) = _
    rw [ih,letter_step a (run_unit w hx)]
    rfl

theorem run_distance (w : List Letter) {x y : Point} (hx : x ∈ unit) (hy : y ∈ unit) :
    sq (run w x-run w y) = scale w x * scale w y * sq (x-y) := by
  induction w with
  | nil => simp [scale,run,compose]
  | cons a w ih =>
    change sq (step a (run w x)-step a (run w y)) = _
    rw [step_distance a (run_unit w hx) (run_unit w hy),ih,scale,scale]
    ring

theorem scale_bounds (w : List Letter) {x : Point} (hx : x ∈ unit) :
    (1/25 : ℝ)^w.length ≤ scale w x ∧ scale w x ≤ (1/9 : ℝ)^w.length := by
  induction w with
  | nil => simp [scale]
  | cons a w ih =>
    have h := factor_bounds a.1 (run_unit w hx)
    rw [scale,List.length_cons,pow_succ',pow_succ' (1/9 : ℝ)]
    exact ⟨mul_le_mul h.1 ih.1 (by positivity) ((by norm_num : (0:ℝ) ≤ 1/25).trans h.1),
      mul_le_mul h.2 ih.2 ((show 0 ≤ (1/25 : ℝ)^w.length by positivity).trans ih.1) (by norm_num)⟩

theorem scale_pos (w : List Letter) {x : Point} (hx : x ∈ unit) :
    0 < scale w x := lt_of_lt_of_le (by positivity) (scale_bounds w hx).1

theorem run_attractor (w : List Letter) {x : Point} (hx : x ∈ attractor) :
    run w x = eval (w.map Prod.fst) x := by
  apply Option.some.inj
  rw [← action_run _ (in_unit hx),split_action]
  have fix : spins (w.map Prod.snd) (some x) = some x := by
    rw [on_axis hx]
    exact spins_axis _ (some x.1)
  rw [fix,digits_eval _ (in_unit hx)]

theorem same_scale {w z : List Letter} (h : w.map Prod.fst = z.map Prod.fst)
    {x : Point} (hx : x ∈ attractor) : scale w x = scale z x := by
  induction w generalizing z with
  | nil =>
    have e : z = [] := by simpa using h
    rw [e]
  | cons a w ih =>
    cases z with
    | nil => simp at h
    | cons b z =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [scale,scale,run_attractor _ hx,run_attractor _ hx,h.1,h.2,ih h.2]

def weight (w : List Letter) : ℝ := sSup (scale w '' attractor)

theorem same_weight (w z : List Letter) (h : restrictAxis w = restrictAxis z) :
    weight w = weight z := by
  apply congrArg sSup
  exact image_congr fun _ hx => same_scale ((same_restriction w z).mp h) hx

theorem weight_bounds (w : List Letter) :
    (1/25 : ℝ)^w.length ≤ weight w ∧ weight w ≤ (1/9 : ℝ)^w.length := by
  have bounded : ∀ r ∈ scale w '' attractor, r ≤ (1/9 : ℝ)^w.length := by
    rintro _ ⟨x,hx,rfl⟩
    exact (scale_bounds _ (in_unit hx)).2
  have mem := mem_image_of_mem (scale w) contains_zero
  exact ⟨(scale_bounds _ (in_unit contains_zero)).1.trans (le_csSup ⟨_,bounded⟩ mem),
    csSup_le ⟨_,mem⟩ bounded⟩

end MobiusOverlaps.Example
