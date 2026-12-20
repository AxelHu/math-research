import WeightedSpectrum.AffinePure

/-! An explicit probability on distinct products. It assigns mass
one third to the pure high class and two thirds to the pure low class.
All functionals below sum only over the designated positive support. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Finset
open scoped Classical

variable (S : System)

structure Law (n : ℕ) (T : Finset Label) (ν : Label → ℝ) : Prop where
  supported : T ⊆ S.products n
  positive : ∀ g ∈ T, 0 < ν g
  total : ∑ g ∈ T, ν g = 1

def trial (n : ℕ) := S.highMaps n ∪ S.lowMaps n

def trialMass (n : ℕ) (g : Label) : ℝ :=
  if g ∈ S.highMaps n then (1/3)/(S.b : ℝ)^n else
  if g ∈ S.lowMaps n then (2/3)/(S.d : ℝ)^n else 0

theorem trial_high {n : ℕ} {g : Label} (hg : g ∈ S.highMaps n) :
    S.trialMass n g = (1/3)/(S.b : ℝ)^n := if_pos hg

theorem trial_low (hs : S.b < S.a^2) {n : ℕ} (hn : 0 < n)
    {g : Label} (hg : g ∈ S.lowMaps n) :
    S.trialMass n g = (2/3)/(S.d : ℝ)^n := by
  have hnot := disjoint_left.mp (S.pure_disjoint hs hn).symm hg
  simp only [trialMass, if_neg hnot, if_pos hg]

theorem trial_supported (n : ℕ) : S.trial n ⊆ S.products n := by
  intro g hg
  rcases mem_union.mp hg with h | h
  · obtain ⟨w, hw, he, _⟩ := S.high_realization 0 h
    exact mem_image.mpr ⟨w,hw,he⟩
  · obtain ⟨w, hw, he, _⟩ := S.low_realization 0 h
    exact mem_image.mpr ⟨w,hw,he⟩

theorem trial_pos (hs : S.b < S.a^2) {n : ℕ} (hn : 0 < n)
    {g : Label} (hg : g ∈ S.trial n) : 0 < S.trialMass n g := by
  rcases mem_union.mp hg with h | h
  · rw [S.trial_high h]
    have := S.b_real
    positivity
  · rw [S.trial_low hs hn h]
    have := S.d_real
    positivity

theorem trial_split (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    {n : ℕ} (hn : 0 < n) {f : Label → ℝ} {H L : ℝ}
    (hh : ∀ g ∈ S.highMaps n, f g = H)
    (hl : ∀ g ∈ S.lowMaps n, f g = L) :
    ∑ g ∈ S.trial n, S.trialMass n g * f g = H/3 + 2*L/3 := by
  have hb := S.b_real
  have hd := S.d_real
  rw [trial, sum_union (S.pure_disjoint hs hn)]
  congr 1
  · calc
      _ = ∑ _g ∈ S.highMaps n, (1/3)/(S.b : ℝ)^n * H := by
        refine sum_congr rfl fun g hg => ?_
        rw [S.trial_high hg, hh g hg]
      _ = H/3 := by
        rw [sum_const, nsmul_eq_mul, S.highMaps_card hc, Nat.cast_pow]
        field_simp
  · calc
      _ = ∑ _g ∈ S.lowMaps n, (2/3)/(S.d : ℝ)^n * L := by
        refine sum_congr rfl fun g hg => ?_
        rw [S.trial_low hs hn hg, hl g hg]
      _ = 2*L/3 := by
        rw [sum_const, nsmul_eq_mul, S.lowMaps_card, Nat.cast_pow]
        field_simp

theorem trial_law (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    {n : ℕ} (hn : 0 < n) : S.Law n (S.trial n) (S.trialMass n) := by
  refine ⟨S.trial_supported n, fun _ => S.trial_pos hs hn, ?_⟩
  have h := S.trial_split hc hs hn (f := fun _ => 1) (H := 1) (L := 1)
    (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [mul_one] at h
  exact h.trans (by norm_num)

theorem trial_le (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    {n : ℕ} (hn : 0 < n) {f : Label → ℝ} {H L : ℝ}
    (hh : ∀ g ∈ S.highMaps n, f g ≤ H)
    (hl : ∀ g ∈ S.lowMaps n, f g ≤ L) :
    ∑ g ∈ S.trial n, S.trialMass n g * f g ≤ H/3 + 2*L/3 := by
  let F : Label → ℝ := fun g => if g ∈ S.highMaps n then H else L
  have he : ∑ g ∈ S.trial n, S.trialMass n g * F g = H/3 + 2*L/3 := by
    refine S.trial_split hc hs hn (fun _ hg => if_pos hg) (fun _ hg => ?_)
    exact if_neg (disjoint_left.mp (S.pure_disjoint hs hn).symm hg)
  refine le_trans ?_ he.le
  refine sum_le_sum fun g hg => mul_le_mul_of_nonneg_left ?_ (S.trial_pos hs hn hg).le
  by_cases h : g ∈ S.highMaps n
  · exact (hh g h).trans_eq (if_pos h).symm
  · exact (hl g ((mem_union.mp hg).resolve_left h)).trans_eq (if_neg h).symm

end WeightedSpectrum.Affine.System
