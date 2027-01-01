import Recovery.Application

/-! # Uniqueness and change of the initial height -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Solution

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M f g : S → ℝ} {D J L U : ℝ} {s : S}

structure Solution (P : Chain S I) (H f : S → ℝ) : Prop where
  dead : ∀ s, H s ≤ 0 → f s = 0
  mean : ∀ s, 0 < H s → f s = P.step f s
  error : ∃ C : ℝ, ∀ s, 0 < H s → |f s - H s| ≤ C

lemma solution (w : Walk P H M D J) (L : ℝ) :
    Solution P (Heights.lift H L) (V P H M D L) := by
  refine ⟨fun _ hh ↦ Heights.dead w hh,fun _ hh ↦ harmonic w hh,2*D+J,?_⟩
  intro s hs
  have h₁ := Heights.control w hs
  have h₂ := (le_max_right _ _).trans (Heights.lower w L s)
  unfold Heights.lift
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,abs_le.mp (w.correct s),w.J0]

lemma residual (hf : Solution P H f) (hg : Solution P H g)
    {C : ℝ} (hc : ∀ s, 0 < H s → f s - g s ≤ C)
    (n : ℕ) (s : S) :
    f s - g s ≤ C * P.live H n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : 0 < H s
    · simpa only [Chain.live,if_pos h,mul_one] using hc s h
    simp only [Chain.live,if_neg h,hf.dead s (le_of_not_gt h),hg.dead s (le_of_not_gt h),
      sub_zero,mul_zero,le_refl]
  | succ n ih =>
    by_cases h : 0 < H s
    · rw [hf.mean s h,hg.mean s h]
      simp only [Chain.live,if_pos h]
      rw [← P.step_smul]
      unfold Chain.step
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (ih _) (P.nonneg _ _)
    simp only [Chain.live,if_neg h,hf.dead s (le_of_not_gt h),hg.dead s (le_of_not_gt h),
      sub_zero,mul_zero,le_refl]

def Vanishing (P : Chain S I) (H : S → ℝ) :=
  ∀ s, 0 < H s → ∀ ε : ℝ, 0 < ε → ∃ n, P.live H n s ≤ ε

theorem precedes (h : Vanishing P H) (hf : Solution P H f) (hg : Solution P H g) :
    f ≤ g := by
  obtain ⟨A,hA⟩ := hf.error
  obtain ⟨B,hB⟩ := hg.error
  let C := 1 + |A+B|
  have hc : 0 < C := by unfold C; positivity
  have hh (x) (hx : 0 < H x) : f x - g x ≤ C := by
    unfold C
    linarith only [(abs_le.mp (hA x hx)).2,(abs_le.mp (hB x hx)).1,le_abs_self (A+B)]
  intro s
  by_cases hs : 0 < H s
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n,hn⟩ := h s hs (ε/C) (by positivity)
    linarith only [residual hf hg hh n s,(le_div_iff₀' hc).mp hn]
  rw [hf.dead s (le_of_not_gt hs),hg.dead s (le_of_not_gt hs)]

theorem canonical (h : Vanishing P H) (hf : Solution P H f) (hg : Solution P H g) :
    f = g :=
  le_antisymm (precedes h hf hg) (precedes h hg hf)

end Solution

section Vertical

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {g : S → I → ℝ} {L U : ℝ} {s : S}
variable (d : Clock (P.lift g) Prod.snd)

def offset (c : ℝ) (s : S × ℝ) := (s.1,s.2+c)

lemma commutes (g : S → I → ℝ) (P : Chain S I) (c : ℝ) (s : S × ℝ) (i : I) :
    (P.lift g).move (offset c s) i = offset c ((P.lift g).move s i) := by
  change (P.move s.1 i,s.2 + c + g s.1 i) =
    (P.move s.1 i,s.2 + g s.1 i + c)
  rw [add_right_comm]

lemma origin (c L : ℝ) (s : S × ℝ) :
    Heights.lift Prod.snd L (offset c s) = Heights.lift Prod.snd (L+c) s :=
  (add_right_comm s.2 c L).trans (add_assoc _ _ _)

lemma new_origin {f : S × ℝ → ℝ}
    (hf : Solution (P.lift g) (Heights.lift Prod.snd L) f) (c : ℝ) :
    Solution (P.lift g) (Heights.lift Prod.snd (L+c)) (fun s ↦ f (offset c s)) := by
  refine ⟨?_,?_,?_⟩
  · intro s hs
    exact hf.dead _ ((origin c L s).trans_le hs)
  · intro s hs
    rw [hf.mean _ (by rw [origin]; exact hs)]
    unfold Chain.step
    simp only [commutes]
    rfl
  · obtain ⟨C,hC⟩ := hf.error
    refine ⟨C,fun s hs ↦ ?_⟩
    rw [← origin] at hs ⊢
    exact hC _ hs

theorem vertical (c L : ℝ) (s : S × ℝ) :
    V (P.lift g) Prod.snd d.M d.D L (offset c s) =
      V (P.lift g) Prod.snd d.M d.D (L+c) s :=
  congrFun (canonical (fades d.walk d.variance d.pos (L+c))
    (new_origin (solution d.walk L) c) (solution d.walk (L+c))) s

theorem independent (d' : Clock (P.lift g) Prod.snd) (L : ℝ) :
    V (P.lift g) Prod.snd d.M d.D L =
      V (P.lift g) Prod.snd d'.M d'.D L :=
  canonical (fades d.walk d.variance d.pos L)
    (solution d.walk L) (solution d'.walk L)

end Vertical

end BranchLaw
end
