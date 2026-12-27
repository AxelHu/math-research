import Staircase
import IsolatedClusters.Windows

/-!
# Constant shear on the selected horizontal shelves

The window here already uses the smaller outer radius from the
lower-spectrum proof. We keep the endpoint net separate from the
one-ball argument.
-/

noncomputable section

namespace IsolatedClusters.Shelves

open Staircase

theorem coordinate (x y : E) : |x.1 - y.1| ≤ eu x y :=
  (components x y).1.trans (eu_compare x y).1

private theorem diagonal (z : E) : eu z z = 0 := by simp [eu]

def selected (n : ℕ) (v : E) : Prop := ∃ x ∈ K, v = G^[n] (F x)

theorem window (n : ℕ) : Window K eu Prod.fst F^[n] (selected n)
    (node n (0, 1)) (specRadius n) (4 * inner n) := by
  have hp := pow_pos r_pos n
  have hn := pow_le_one₀ r_pos.le r_lt.le (n := n)
  have hout : specRadius n < r ^ n * ((r ^ n) ^ 2 / 128) := by
    unfold specRadius
    linarith [pow_pos hp 3]
  refine ⟨node_mem n K_start, ?_, ?_, ?_⟩
  · intro y hy hd
    have hcut : r ^ n * ((r ^ n) ^ 2 / 128) ≤ r ^ n / 4 := by
      rw [div_eq_mul_one_div (r ^ n) 4]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hp.le
    exact F_near n (K_right.iterate n (K_left K_start)) hy
      (((coordinate _ _).trans hd).trans_lt (hout.trans_le hcut))
  · intro v hv he
    have hs := he.trans_lt hout
    unfold node at hs
    rw [F_hor, F_hor, ← mul_sub, abs_mul, abs_of_pos hp] at hs
    exact shelf_near n K_start hv ((mul_lt_mul_iff_right₀ hp).mp hs)
  · rintro v _ ⟨x, hx, rfl⟩
    change eu (node n (0, 1)) (node n x) < 4 * inner n
    linarith [(eu_compare (node n (0, 1)) (node n x)).2, node_size n K_start hx,
      inner_pos n]

theorem windows : Windows K eu Prod.fst := by
  intro L ε hL hε
  have hk : 0 < 1 / (2048 * (L + 1)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hε hk) r_lt
  have h₁ := (lt_min_iff.mp hn).1
  have h₂ := (lt_div_iff₀ (by positivity : 0 < 2048 * (L + 1))).mp (lt_min_iff.mp hn).2
  have hp := pow_pos r_pos n
  have hin : inner n = (r ^ n) ^ 4 := by
    rw [Staircase.inner, b, mul_pow, ← pow_mul, Nat.mul_comm 3 n, pow_mul]
    ring
  have hlt : (L + 1) * (4 * inner n) < specRadius n := by
    rw [hin, specRadius]
    linarith [mul_lt_mul_of_pos_right h₂ (pow_pos hp 3)]
  have hsmall : specRadius n < ε := by
    have h₃ : (r ^ n) ^ 3 ≤ r ^ n := pow_le_of_le_one hp.le
      (pow_le_one₀ r_pos.le r_lt.le) (by decide : (3 : ℕ) ≠ 0)
    unfold specRadius
    linarith
  have hi := inner_pos n
  exact ⟨_, _, _, _, _, by positivity, by nlinarith, hsmall, by linarith, window n⟩

theorem spectrum_zero (θ : ℝ) (lo : 3 / 4 ≤ θ) (hi : θ < 1) :
    spectrumExponents K eu θ = {0} := by
  ext s
  constructor
  · rintro ⟨hs, c, ε, hc, hε, hlaw⟩
    rcases hs.eq_or_lt with he | hpos
    · exact Set.mem_singleton_iff.mpr he.symm
    obtain ⟨z, hz, _, _, R, hρ, hlt, hR, _, P, hcvr, hcard⟩ :=
      lower_spectrum_fails θ lo hi s c ε hpos hc hε
    exact False.elim (hcard.not_ge (hlaw z hz R _ hρ hlt hR rfl P hcvr))
  · rintro rfl
    exact ⟨le_rfl, law_zero diagonal _⟩

theorem conclusions :
    (¬ Uniform K eu) ∧ lowerExponents K eu = {0} ∧ quasiExponents K eu = {0} ∧
    ∀ θ : ℝ, 3 / 4 ≤ θ → θ < 1 → spectrumExponents K eu θ = {0} :=
  ⟨windows.fail_uniform coordinate, windows.lower_zero coordinate diagonal,
    quasi_zero_of_spectrum diagonal (by norm_num : (0:ℝ) < 3 / 4) (by norm_num)
      (spectrum_zero (3 / 4) le_rfl (by norm_num)), spectrum_zero⟩

end IsolatedClusters.Shelves
