import SharpChain.ProfileBound

/-! Solving the recurrence for constant widths. An affine penalty on
the number of two-step pieces will also handle a total point budget. -/

noncomputable section
namespace SharpChain.Profile

open SharpChain.Separation

def linearBound (u : ℝ) (d : ℕ) : ℝ :=
  (↑(d/2) : ℝ) * (1-u) + (↑(d%2) : ℝ) * (11/189+u)

theorem linear_eq {d : ℕ} (hd : 2 ≤ d) (u : ℝ) :
    linearBound u d = Path.sharp d - (singleCount d : ℝ) * u := by
  unfold linearBound Path.sharp singleCount
  rw [Nat.cast_sub (show d%2 ≤ d/2 by omega)]
  ring

theorem linear_two (u : ℝ) : linearBound u 2 = 1-u := by
  norm_num [linearBound]

theorem linear_three (u : ℝ) : linearBound u 3 = 200/189 := by
  norm_num [linearBound]

theorem linear_add {u : ℝ} (hu : u ≤ 1/4) (d e : ℕ) :
    linearBound u d + linearBound u e ≤ linearBound u (d+e) := by
  unfold linearBound
  by_cases h : d%2 + e%2 < 2
  · rw [show (d+e)/2 = d/2 + e/2 by omega, show (d+e)%2 = d%2 + e%2 by omega,
      Nat.cast_add,Nat.cast_add]
    exact le_of_eq (by ring)
  rw [show (d+e)/2 = d/2 + e/2 + 1 by omega, show (d+e)%2 = 0 by omega,
    show d%2 = 1 by omega, show e%2 = 1 by omega,
    Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  linarith only [hu]

theorem value_upper {W : ℕ → ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hw : ∀ j, unitValue (W j) ≤ 1-u) (d : ℕ) :
    value W d ≤ linearBound u d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|_|_|k
    · norm_num [value,linearBound]
    · norm_num [value,linearBound]
      linarith only [hu]
    · rw [value,linear_two]
      exact hw 1
    · change value W (k+3) ≤ linearBound u (k+3)
      rw [value]
      refine max_le ?_ ?_
      · have hl := linear_add hu' (k+1) 2
        rw [linear_two] at hl
        exact (add_le_add (ih (k+1) (by omega)) (hw (k+2))).trans hl
      have hl := linear_add hu' k 3
      rw [linear_three] at hl
      exact (add_le_add_left (ih k (by omega)) (200/189)).trans hl

/-- The recurrence has this closed form already at constant width four.
The higher width threshold is only used in the lattice estimate. -/
theorem uniform_value {n d : ℕ} (hn : 4 ≤ n) (hd : 2 ≤ d) :
    value (fun _ => n) d = Path.sharp d - (singleCount d : ℝ)/n := by
  have ha : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) ha
  have hc := value_upper (W := fun _ => n) (by positivity) hb (fun _ => le_rfl) d
  rw [linear_eq hd,mul_one_div] at hc
  have hf := value_floor (W := fun _ => n) (show 1 ≤ n by omega) (fun _ => le_rfl) 0 d hd
  rw [Nat.zero_add,value_zero,sub_zero] at hf
  exact le_antisymm hc hf

open scoped Classical
universe u
variable {α : Type u} [Lattice α] [OrderBot α] [OrderTop α]
    {S : Finset α} {r : α → ℕ} {w : α → ℝ} {n : ℕ}

theorem uniform_width (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥)
    (hw : ∀ x, 0 ≤ w x) (hn : 9600 ≤ n)
    (hl : ∀ i, 1 ≤ i → i < r ⊤ - r ⊥ →
      (positiveLevel S r w (r ⊥ + i)).card ≤ n) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤
        (Path.sharp (r ⊤ - r ⊥) - (singleCount (r ⊤ - r ⊥) : ℝ)/n) * crossMass S S w := by
  rw [← uniform_value (show 4 ≤ n by omega) hd]
  exact rank_profile hr hd hw (fun _ _ _ => hn) hl

end SharpChain.Profile
