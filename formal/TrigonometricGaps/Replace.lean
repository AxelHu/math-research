import TrigonometricGaps.Positive
import TrigonometricGaps.Seed
import Mathlib.Order.Interval.Finset.Nat

/-!
Move the omitted frequencies one at a time. Starting at the terminal
block, the first move already makes the lower bound strict on the
entire closed interval. Further moves preserve strictness.
-/

noncomputable section
open Real Set MeasureTheory
open TrigonometricGaps.Exchange

namespace TrigonometricGaps.Grid

variable {k N : ℕ}

/-- The spectral set associated with an integer frequency list. -/
def frequencies (A : Finset ℕ) : Set ℝ :=
  {r | ∃ n ∈ A, (n : ℝ) = r}

@[simp] theorem nat_mem_frequencies {A : Finset ℕ} {n : ℕ} :
    (n : ℝ) ∈ frequencies A ↔ n ∈ A := by
  simp [frequencies]

theorem frequencies_block (N k : ℕ) :
    frequencies (Finset.Ioc k N) = terminal N k := by
  ext x
  simp [frequencies, terminal, and_assoc]

private theorem start (h : k < N) :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧
      Realizes μ (radius N k) (len N k) (sign N k) (terminal N k) False := by
  have hb := radius_pos h
  have hc (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      |angle N k i| + radius N k ≤ π := by
    rw [abs_of_pos (Seed.angle_pos _ _ _), ← Seed.angle_add_radius h]
    exact add_le_add_left ((Seed.angle_mono N k).monotone
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) _
  obtain ⟨μ, _, hμ⟩ := reciprocal hb _ (angle N k) hc
  have h₀ := hμ 0 ⟨by linarith, hb⟩
  have hn : μ ≠ 0 := by
    intro e
    have hpos := h₀.2
    rw [← h₀.1, e, integral_zero_measure] at hpos
    exact lt_irrefl _ hpos
  have hi (x : ℝ) (hx : x ∈ Ioo (-radius N k) (radius N k)) :
      Integrable (fun u => Real.exp (u*x)) μ :=
    Integrable.of_integral_ne_zero ((hμ x hx).1.trans_ne (hμ x hx).2.ne')
  obtain ⟨Q, hQ, he, _⟩ := terminal_seed h
  refine ⟨μ, hn, fun _ => 1, ready_one hi _, dominates_one _, Q, hQ, ?_⟩
  intro x hx
  rw [mix_one, (hμ x hx).1, he x hx, div_eq_mul_inv, Complex.ofReal_mul]
  rfl

private theorem change_set (A : Finset ℕ) {j s : ℕ} (hj : j ∈ A) (hs : s ∉ A) :
    insert (j : ℝ) (frequencies (insert s (A.erase j)) \ {(s : ℝ)}) = frequencies A := by
  ext r
  constructor
  · rintro (rfl | ⟨⟨m, hm, rfl⟩, hn⟩)
    · exact nat_mem_frequencies.mpr hj
    · rw [nat_mem_frequencies]
      rcases Finset.mem_insert.mp hm with e | h
      · exact False.elim (hn (by rw [e]; exact Set.mem_singleton _))
      · exact (Finset.mem_erase.mp h).2
  · rintro ⟨m, hm, rfl⟩
    by_cases e : m = j
    · rw [e]
      exact Set.mem_insert _ _
    · right
      refine ⟨nat_mem_frequencies.mpr (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨e, hm⟩)), ?_⟩
      intro he
      exact hs ((Nat.cast_injective (R := ℝ) (Set.mem_singleton_iff.mp he)) ▸ hm)

private theorem enlarge {μ : Measure ℝ} {b L ε : ℝ} {A : Set ℝ} {p q : Prop}
    (h : Realizes μ b L ε A p) (himp : q → p) : Realizes μ b L ε A q := by
  obtain ⟨f, hr, hd, hrest⟩ := h
  refine ⟨f, hr, ?_, hrest⟩
  intro u
  obtain ⟨a, ha, he, h⟩ := hd u
  exact ⟨a, ha, he, fun t ht => ⟨(h t ht).1, fun hq => (h t ht).2 (himp hq)⟩⟩

private theorem sequence {μ : Measure ℝ} (h : k < N)
    (h₀ : Realizes μ (radius N k) (len N k) (sign N k) (terminal N k) False)
    (m : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N)
    (hc : A.card = N - k) (hm : (A \ Finset.Ioc k N).card ≤ m) :
    Realizes μ (radius N k) (len N k) (sign N k) (frequencies A)
      (A ≠ Finset.Ioc k N) := by
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_cases he : A = Finset.Ioc k N
    · subst A
      rw [frequencies_block]
      exact enlarge h₀ (fun hh => hh rfl)
    let D := Finset.Ioc k N
    have hcard : A.card = D.card := by rw [hc, Nat.card_Ioc]
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp
      (show ¬ A ⊆ D from fun hsub => he (Finset.eq_of_subset_of_card_le hsub hcard.ge))
    obtain ⟨s,hs,hs'⟩ := Finset.not_subset.mp
      (show ¬ D ⊆ A from fun hsub => he (Finset.eq_of_subset_of_card_le hsub hcard.le).symm)
    obtain ⟨hj₀,hjN⟩ := Finset.mem_Ioc.mp (hA hj)
    obtain ⟨hks,hsN⟩ := Finset.mem_Ioc.mp hs
    have hjk : j ≤ k := le_of_not_gt (fun hjk => hj' (Finset.mem_Ioc.mpr ⟨hjk,hjN⟩))
    have hjs : j < s := hjk.trans_lt hks
    let B := insert s (A.erase j)
    have hB : B ⊆ Finset.Ioc 0 N := by
      apply Finset.insert_subset
      · exact Finset.mem_Ioc.mpr ⟨hj₀.trans hjs,hsN⟩
      · exact (Finset.erase_subset j A).trans hA
    have hnot : j ∉ B := by simp [B,hjs.ne]
    have hcB : B.card = N-k := by
      rw [show B = insert s (A.erase j) by rfl,
        Finset.card_insert_of_notMem (by simp [hs']), Finset.card_erase_of_mem hj, hc]
      omega
    have hsmall : (B \ D).card < m := by
      apply lt_of_lt_of_le _ hm
      apply Finset.card_lt_card
      have hsub : B \ D ⊆ A \ D := by
        intro l hl
        obtain ⟨hlB,hlD⟩ := Finset.mem_sdiff.mp hl
        rcases Finset.mem_insert.mp hlB with rfl | e
        · exact False.elim (hlD hs)
        · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp e).2,hlD⟩
      exact (Finset.ssubset_iff_of_subset hsub).mpr
        ⟨j, Finset.mem_sdiff.mpr ⟨hj,hj'⟩, fun e => hnot (Finset.mem_sdiff.mp e).1⟩
    have hp := ih _ hsmall B hB hcB le_rfl
    have hL : s < len N k := by unfold len; omega
    have hnext := hp.step (j := j) (s := s) (radius_pos h) (by exact_mod_cast hj₀)
      (by exact_mod_cast hjs) (by exact_mod_cast hL) (mt nat_mem_frequencies.mp hnot)
    dsimp only [B] at hnext
    rw [change_set A hj hs'] at hnext
    exact enlarge hnext (fun _ => trivial)

/-- Every nonterminal spectrum of the given size admits a strictly positive
test on the closed interval of critical length. -/
theorem strict_witness (h : k < N) {A : Finset ℕ} (hA : A ⊆ Finset.Ioc 0 N)
    (hc : A.card = N-k) (hne : A ≠ Finset.Ioc k N) :
    ∃ Q, Band (frequencies A) Q ∧
      ∀ x ∈ Icc (-radius N k) (radius N k), 0 < (Q x).re := by
  obtain ⟨μ, hμ, h₀⟩ := start h
  have hp := sequence h h₀ _ A hA hc le_rfl
  have he : |sign N k| = 1 := by simp [sign, abs_pow]
  exact (enlarge (q := True) hp (fun _ => hne)).positive hμ (radius_pos h)
    (Seed.length_pos _ _) he

end TrigonometricGaps.Grid
