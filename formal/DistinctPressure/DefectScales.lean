import DistinctPressure.DefectClosure
import DistinctPressure.DefectWindow

/-! A subsequential bridge from scale tests to the infimum argument.
The number of tested windows is chosen before any packet-dependent
threshold. The tail constant is fixed before passing to large n. -/

noncomputable section
namespace DistinctPressure.Defect
open Pressure

variable {α ι : Type*} [Monoid α] {S : System α}
  {D b : ℝ} {pack : ι → Packet} {p : ℕ → α → ℝ}

/-- A family of finite tests along possibly different subsequences.
The last two estimates express sublinear remainder bounds. The actual
terminal separating level never occurs in the threshold on n. -/
def HasScales (S : System α) (D b : ℝ) (pack : ι → Packet) (p : ℕ → α → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ i : ι, ∀ J : ℕ, 0 < J →
    ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
      ∃ (n : ℕ) (j : ι) (A B : ℝ → ℝ) (x : ℕ → Reading) (e R : ℝ),
        N ≤ n ∧ (pack j).slots = (pack i).copies b n * (pack i).slots ∧
        ScaleTests A B x (pack i) (pack j) n ((pack i).copies b n) J D
          (entropy (S.maps n) (p n)) (meanLoss (S.maps n) (p n) S.scale)
          (-bits S.lo) θ θ θ C e R ∧
        (∀ k < J, (x k).error ≤ τ * n) ∧ e * R ≤ τ * n

/-- A fixed finite list of windows works for every support with at most
the given number of bits per original letter. -/
theorem window_count {M δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 0 < J ∧ M < δ * J := by
  obtain ⟨k, hk⟩ := exists_nat_gt (M/δ)
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  have h := (div_lt_iff₀ hδ).mp hk
  rw [Nat.cast_succ]
  linarith

theorem absorb_tail_constant {C τ : ℝ} {N n : ℕ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hn : max (max N 1) ⌈4*C/τ⌉₊ ≤ n) :
    4*C/(3*(n : ℝ)^2) ≤ τ/3 * n := by
  have h1 : 1 ≤ n := by omega
  have h2 : ⌈4*C/τ⌉₊ ≤ n := by omega
  have hl := (Nat.le_ceil (4*C/τ)).trans (Nat.cast_le.mpr h2)
  have hlim := (div_le_iff₀ hτ).mp hl
  have hsq := one_le_pow₀ (show (1 : ℝ) ≤ n by exact_mod_cast h1) (n := 2)
  calc
    _ ≤ 4*C/3 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (show (3 : ℝ) ≤ 3*(n : ℝ)^2 by linarith only [hsq])
    _ ≤ _ := by linarith only [hlim]

/-- Selection of j, absorption of 4C/(3h²) and the class-count
term, and the construction of the raw estimates for a single reading. -/
theorem HasScales.canRead (h : HasScales S D b pack p)
    (hp : ∀ n, S.Target n (p n)) : CanRead S D b pack p := by
  intro θ hθ hθ1 i τ hτ N
  obtain ⟨J, hJ, hcount⟩ := window_count (M := bits S.letters.card) hθ
  obtain ⟨C, hC⟩ := h θ hθ hθ1 i J hJ
  obtain ⟨n, j, A, B, x, e, R, hn, hslots, tests, hlocal, htail⟩ :=
    hC (τ/3) (by positivity) (max (max N 1) ⌈4*C/τ⌉₊)
  have hnp : 0 < n := by omega
  obtain ⟨k, hk, y, hy, herr⟩ := tests.choose hnp (hp n).entropy_upper hcount
  refine ⟨n, j, y, by omega, hslots, hy, ?_⟩
  have hrem := absorb_tail_constant tests.constant_nonneg hτ hn
  linarith only [herr, hrem, hlocal k hk, htail]

theorem pressure_nonpos_of_scales [Nonempty ι] (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hb : 0 < b) (hinfo : ∀ i, (pack i).information ≤ D * (pack i).lyapunov)
    (htests : HasScales S D b pack (S.law D)) : S.pressure D ≤ 0 :=
  pressure_nonpos hD hD1 hb hinfo (htests.canRead (S.law_admissible hD hD1))

/-- The lower bound with explicit finite-window and averaged tail inputs.
The support, mass, cardinality, short gap and surplus are all derived. -/
theorem lower_bound_of_scales [Nonempty ι] {s₀ : ℝ} (hroot : S.pressure s₀ = 0)
    (hD : 0 ≤ D)
    (hcase : D < 1 → SingleRead S D (S.law D) ∨
      ∃ b > 0, (∀ i, (pack i).information ≤ D * (pack i).lyapunov) ∧
        HasScales S D b pack (S.law D)) :
    min 1 s₀ ≤ D := by
  apply lower_bound (pack := pack) hroot hD
  intro hD1
  rcases hcase hD1 with h | ⟨b, hb, hi, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, hb, hi, h.canRead (S.law_admissible hD hD1.le)⟩

end DistinctPressure.Defect
