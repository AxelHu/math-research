import CayleyGame.Klein

/-!
# All integer moduli

Multiplying the modulus by an odd number does not change the test.
Repeat a passing word that many times, then restore the target count
by an even multiple passing over the integers. Modulus zero denotes
the integral test.
-/

namespace CayleyGame

open Subgroup

variable {H : Type*} [Group H] [DecidableEq H] {m k : ℤ}

lemma PassesMod.weaken {d : ℤ} (h : PassesMod H m k) (hd : d ∣ m) :
    PassesMod H d k := by
  obtain ⟨v, hv, hc, hm⟩ := h
  exact ⟨v, hv, hc, fun a t u e => hd.trans (hm a t u e)⟩

variable [Fintype H]

lemma PassesMod.append {l : ℤ} (h : PassesMod H m k) (g : PassesMod H m l) :
    PassesMod H m (k+l) := by
  obtain ⟨v, hv, hc, hm⟩ := h
  obtain ⟨w, hw, hd, hn⟩ := g
  refine ⟨v ++ w, by rw [List.length_append]; exact hv.add hw, hc.append hv hd, ?_⟩
  intro a t u e
  rw [List.map_append, mixed_append, hd.weight.balanced, mul_zero, add_zero]
  exact dvd_add (hm _ _ _ e) (hn _ _ _ e)

lemma PassesMod.scale (h : PassesMod H m k) (n : ℕ) :
    PassesMod H (n*m) (n*k) := by
  obtain ⟨v, hv, hc, hm⟩ := h
  suffices lift : ∃ w : List (Row H), Even w.length ∧ Counts w (n*k) ∧
      ∀ a t u, mixed (delta t) (delta u) (w.map (question a)) =
        n * mixed (delta t) (delta u) (v.map (question a)) by
    obtain ⟨w, hw, hd, hn⟩ := lift
    refine ⟨w, hw, hd, fun a t u e => ?_⟩
    rw [hn]
    exact mul_dvd_mul_left _ (hm a t u e)
  induction n with
  | zero =>
    refine ⟨[], ⟨0, rfl⟩, ?_, ?_⟩
    · constructor <;> intro i <;> simp [alternating]
    · simp [mixed]
  | succ n ih =>
    obtain ⟨w, hw, hd, hn⟩ := ih
    refine ⟨w ++ v, by rw [List.length_append]; exact hw.add hv, ?_, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul]
      exact hd.append hw hc
    intro a t u
    rw [List.map_append, mixed_append, hn, hc.weight.balanced, Nat.cast_succ]
    ring

lemma odd_factor_iff (P : Sylow 2 H) {q : ℤ} (hq : Odd q) :
    PassesMod H (q*m) k ↔ PassesMod H m k := by
  refine ⟨fun h => h.weaken (dvd_mul_left _ _), fun h => ?_⟩
  have ho : Odd (q.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 q with hq' | hq'
    · rwa [abs_of_nonneg hq']
    · rw [abs_of_nonpos hq']
      exact hq.neg
  have he : Even (k - q.natAbs*k) := by
    rw [← one_sub_mul]
    exact (odd_one.sub_odd ho).mul_right _
  have hd : q*m ∣ (q.natAbs : ℤ)*m := by
    rw [Int.natCast_natAbs]
    apply mul_dvd_mul_right
    rcases le_total 0 q with hq' | hq'
    · rw [abs_of_nonneg hq']
    · rw [abs_of_nonpos hq']
      exact (dvd_refl _).neg_right
  have hl := ((passes_iff P _).mpr (.inl he)).modular (q*m)
  simpa only [add_sub_cancel] using ((h.scale q.natAbs).weaken hd).append hl

theorem passes_mod_iff (P : Sylow 2 H) (m k : ℤ) :
    PassesMod H m k ↔ Even k ∨ IsCyclic P ∨ Odd m ∨
      (¬ 4 ∣ m ∧ IsKleinFour P ∧ normalizer (P : Set H) ≤ centralizer (P : Set H)) := by
  by_cases h4 : 4 ∣ m
  · have hn : ¬ Odd m := by obtain ⟨q, hq⟩ := h4; rw [Int.odd_iff]; omega
    simp only [hn, not_true_eq_false, h4, false_and, or_false]
    exact ⟨fun h => (mod_four_iff P k).mp (h.weaken h4),
      fun h => ((passes_iff P k).mpr h).modular _⟩
  by_cases ho : Odd m
  · have hp : PassesMod H 1 k := by
      obtain ⟨v, hv, hc⟩ := integer_word (H := H) k
      exact ⟨v, hv, hc.counts, fun _ _ _ _ => one_dvd _⟩
    exact iff_of_true (by simpa using (odd_factor_iff P ho).mpr hp) (.inr (.inr (.inl ho)))
  obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp ho)
  have hqo : Odd q := by rw [Int.odd_iff]; omega
  simp only [ho, h4, not_false_eq_true, true_and, false_or]
  rw [hq, mul_comm 2 q, odd_factor_iff P hqo, mod_two_iff P]

end CayleyGame
