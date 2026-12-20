import SharpChain.LawSharp

/-! Exact values for finite-support laws subject to local capacities,
a total interior support budget, or both. -/

noncomputable section
namespace SharpChain.Profile

open MeasureTheory Sample SharpChain.Separation
open scoped Classical

def profileTest (W : ℕ → ℕ) (d : ℕ) (B : ℕ → Prop) : Test :=
  fun _ _ _ _ r S w =>
    (∀ j, 1 ≤ j → j < d → (positiveLevel S r w (r ⊥+j)).card ≤ W j) ∧
    B (internalSupport S w).card

def totalTest (n : ℕ) : Test :=
  fun _ _ _ _ _ S w => (internalSupport S w).card ≤ n

variable {W : ℕ → ℕ} {B : ℕ → Prop} {d n k q N : ℕ} {D : ℝ}

theorem SharpAt.law (h : SharpAt W d B D) :
    LawSharp (profileTest W d B) d D := by
  obtain ⟨hp,⟨he,_⟩,c,hc,U,T,_,ht,hu⟩ := h
  refine LawSharp.of_upper hp ⟨W,c,U,U.probability hp ht hu,?_⟩ ?_
  · intro w hw
    exact ⟨U.level_count w,by rwa [U.positive_count hw]⟩
  intro α _ _ _ _ r μ _ S ho hr hd _ hs hC
  haveI := singletons ho
  obtain ⟨K,_,hK,hb⟩ := he α r S (atom μ) hr hd (atom_nonneg μ) hC.1 hC.2
  exact hs.bound hK hb

theorem law_profile_exact (hd : 2 ≤ d) (hw : ∀ j, 1 ≤ j → j < d → 9600 ≤ W j) :
    LawSharp (profileTest W d (fun _ => True)) d (value W d) :=
  (profile_exact hd hw).law

theorem law_joint_exact (H : Settings k q) (hd : 2 ≤ d)
    (hw : ∀ j, 1 ≤ j → j < d → k ≤ W j) (hn : baseCost q d ≤ n) :
    ∃ D, IsGreatest (feasible W k d n) D ∧ LawSharp (profileTest W d (fun m => m ≤ n)) d D := by
  obtain ⟨z,hz,hs⟩ := joint_exact H hd hw hn
  exact ⟨z,hz,hs.law⟩

theorem law_uniform_total_exact (hd : 2 ≤ d) (hN : 9600 ≤ N) (hq : 19221 ≤ average d n) :
    LawSharp (profileTest (fun _ => N) d (fun m => m ≤ n)) d
      (Path.sharp d - max (budgetLoss d n) ((singleCount d:ℝ)/N)) :=
  (uniform_total_exact hd hN hq).law

theorem law_total_exact (hd : 2 ≤ d) (hq : 19221 ≤ average d n) :
    let D := Path.sharp d - budgetLoss d n
    LawSharp (totalTest n) d D ∧
      ∃ U : Witness (fun _ => average d n + 1) d n D, U.ProbAttained := by
  obtain ⟨⟨he,_⟩,U,T,_,ht,hu⟩ := total_exact hd hq
  have hp := balanced_pos hd hq
  have hw := U.probability hp ht hu
  refine ⟨LawSharp.of_upper hp ⟨_,_,U,hw,?_⟩ ?_,U,hw⟩
  · intro w hw'
    exact (U.positive_count hw').le
  intro α _ _ _ _ r μ _ S ho hr he' _ hs hn
  haveI := singletons ho
  obtain ⟨K,_,hK,hb⟩ := he α r S (atom μ) hr he' (atom_nonneg μ) hn
  exact hs.bound hK hb

end SharpChain.Profile
