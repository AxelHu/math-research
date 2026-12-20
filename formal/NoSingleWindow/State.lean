import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.IntervalCases

/-! Injecting and carrying a delayed digit, including repeated injections. -/
namespace NoSingleWindow

/-- At stage i the first column writes a bit e and the two adjacent
second-column values have fixed compensated sum i. Stage zero is idle. -/
def Injection (d : ℕ) (z e : ℕ → ℕ) : Prop :=
  z 0 = 0 ∧ e 0 = 0 ∧
  ∀ i, 1 ≤ i → i ≤ d → e i ≤ 1 ∧ z i + e i + z (i-1) = i

theorem injection_reaches (d p : ℕ) (hp : p ≤ d) :
    ∃ z e, Injection d z e ∧ z d = p := by
  induction d generalizing p with
  | zero =>
    exact ⟨fun _ => 0, fun _ => 0, ⟨rfl, rfl, by omega⟩, by change 0 = p; omega⟩
  | succ d ih =>
    have prev : ∃ q a : ℕ, q ≤ d ∧ a ≤ 1 ∧ p + a + q = d+1 := by
      by_cases h : p = 0
      · exact ⟨d, 1, by omega⟩
      · exact ⟨d + 1 - p, 0, by omega⟩
    obtain ⟨q, a, hq, ha, hsum⟩ := prev
    obtain ⟨z, e, ⟨hz, he, hi⟩, hzd⟩ := ih q hq
    refine ⟨fun i => if i ≤ d then z i else p,
      fun i => if i ≤ d then e i else a, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hz]
    · simp [he]
    · intro i lo top
      by_cases h : i ≤ d
      · simp only [if_pos h, if_pos (show i-1 ≤ d by omega)]
        exact hi i lo h
      · have h' : i = d+1 := by omega
        subst i
        simpa [hzd] using And.intro ha hsum
    · simp

theorem injection_capacity {d : ℕ} {z e : ℕ → ℕ} (h : Injection d z e)
    {i : ℕ} (hi : i ≤ d) : e i ≤ 1 ∧ z i + e i ≤ d := by
  by_cases h0 : i = 0
  · simp [h0, h.1, h.2.1]
  · have := h.2.2 i (by omega) hi
    omega

/-- After d injections every step holds the compensated value at d.
The final state is still free regardless of the number of holding steps. -/
theorem carry_reaches (d t p : ℕ) (hp : p ≤ d) :
    ∃ z e, Injection d z e ∧ z (d+t) = p ∧
      (∀ i, d < i → i ≤ d+t → e i = 0 ∧ z i + z (i-1) = d) ∧
      ∀ i, i ≤ d+t → e i ≤ 1 ∧ z i + e i ≤ d := by
  induction t generalizing p with
  | zero =>
    obtain ⟨z, e, h, hz⟩ := injection_reaches d p hp
    exact ⟨z, e, h, hz, by omega, fun _ hi => injection_capacity h hi⟩
  | succ t ih =>
    obtain ⟨z, e, ⟨hz, he, hi⟩, hlast, held, valid⟩ := ih (d-p) (by omega)
    refine ⟨fun i => if i ≤ d+t then z i else p,
      fun i => if i ≤ d+t then e i else 0, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [hz]
    · simp [he]
    · intro i lo top
      simp only [if_pos (show i ≤ d+t by omega), if_pos (show i-1 ≤ d+t by omega)]
      exact hi i lo top
    · exact if_neg (by omega)
    · intro i lo top
      by_cases h : i ≤ d+t
      · simp only [if_pos h, if_pos (show i-1 ≤ d+t by omega)]
        exact held i lo h
      · have h' : i-1 = d+t := by omega
        simp only [if_neg h, h', if_pos le_rfl, hlast]
        exact ⟨trivial, Nat.add_sub_of_le hp⟩
    · intro i top
      by_cases h : i ≤ d+t
      · simpa only [if_pos h] using valid i h
      · simp only [if_neg h]
        omega

/-- The new alphabet is the exact sum of a legal final digit and a
carried digit. It has 2(2d)+1 letters when the original has 2d+1. -/
theorem release_iff (d a s : ℕ) :
    (a ≤ 1 ∧ a+s ≤ 2*d) ↔
      ∃ p c : ℕ, p ≤ d ∧ a ≤ 1 ∧ a+c ≤ d ∧ s = c+p := by
  constructor
  · intro h
    exact ⟨min d s, s - min d s, by omega⟩
  · rintro ⟨p, c, hp, ha, hc, hs⟩
    omega

theorem release (d t a s : ℕ) (ha : a ≤ 1) (hs : a+s ≤ 2*d) :
    ∃ (c : ℕ) (z e : ℕ → ℕ), a+c ≤ d ∧ c + z (d+t) = s ∧
      Injection d z e ∧
      (∀ i, d < i → i ≤ d+t → e i = 0 ∧ z i + z (i-1) = d) ∧
      ∀ i, i ≤ d+t → e i ≤ 1 ∧ z i + e i ≤ d := by
  obtain ⟨p, c, hp, _, hc, he⟩ := (release_iff d a s).mp ⟨ha, hs⟩
  obtain ⟨z, e, h, hz, held, legal⟩ := carry_reaches d t p hp
  exact ⟨c, z, e, hc, by omega, h, held, legal⟩

end NoSingleWindow
