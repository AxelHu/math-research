import SeparatedIndicators.Coins

/-!
Matchings of a path with prescribed small edge marginals.
The extra assertion bounds every ordered pair probability. This
applies in particular at the first later label of a gapped pattern.
-/

noncomputable section
namespace SeparatedIndicators.Window
open Finset

theorem path_law (n : ℕ) (θ : ℕ → ℝ) (hzero : θ 0 = 0)
    (hb : ∀ i ≤ n, 0 ≤ θ i ∧ θ i ≤ 1/6) :
    ∃ (α : Type) (_ : Fintype α) (π : α → ℝ) (E : ℕ → α → Prop),
      (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      (∀ i ≤ n, chance π (E i) = θ i) ∧
      (∀ i < n, ∀ a, E i a → ¬E (i+1) a) ∧
      ∀ i j, i < j → j ≤ n → chance π (fun a => E i a ∧ E j a) ≤ θ i/5 := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ _ => False,fun _ => zero_le_one,
      by simp,?_,?_,?_⟩
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi,chance_empty,hzero]
    · intro i hi
      omega
    · intro i j hij hj
      omega
  | succ n ih =>
    obtain ⟨α,inst,π,E,hπ,h1,hm,ha,hj⟩ :=
      ih (fun i hi => hb i (Nat.le.step hi))
    let p := θ (n+1)/(1-θ n)
    have hprev := (hb n (by omega)).2
    have hd : 0 < 1-θ n := by linarith only [hprev]
    have hp : 0 ≤ p := div_nonneg (hb (n+1) le_rfl).1 hd.le
    have hq : p ≤ 1/5 := conditional_fifth (hb (n+1) le_rfl).2 hprev
    let F (i : ℕ) (z : α × Bool) :=
      if i = n+1 then lastEvent (E n) z else E i z.1
    refine ⟨α × Bool,inferInstance,extend π p,F,
      extend_nonneg hπ hp (by linarith only [hq]),extend_sum h1 p,?_,?_,?_⟩
    · intro i hi
      by_cases h : i = n+1
      · subst i
        simp only [F,if_true]
        rw [chance_last h1,hm n le_rfl]
        unfold p
        field_simp
      · simp only [F,if_neg h]
        exact (chance_lift π p (E i)).trans (hm i (by omega))
    · intro i hi z
      by_cases h : i = n
      · subst i
        simp only [F,if_neg (show n ≠ n+1 by omega),if_pos rfl,lastEvent]
        exact fun he hl => hl.2 he
      · simp only [F,if_neg (show i ≠ n+1 by omega),if_neg (show i+1 ≠ n+1 by omega)]
        exact ha i (by omega) z.1
    · intro i j hij hle
      by_cases h : j = n+1
      · subst j
        simp only [F,if_neg (show i ≠ n+1 by omega),if_pos rfl]
        refine (chance_joint hπ hp (E i) (E n)).trans ?_
        rw [hm i (by omega)]
        linarith only [mul_le_mul_of_nonneg_left hq (hb i (by omega)).1]
      · simp only [F,if_neg (show i ≠ n+1 by omega),if_neg h]
        exact (chance_lift π p (fun a => E i a ∧ E j a)).le.trans
          (hj i j hij (by omega))

end SeparatedIndicators.Window
