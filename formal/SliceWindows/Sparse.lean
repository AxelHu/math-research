import SliceWindows.LogCutoff
import Mathlib.Data.Nat.ModEq

/-!
# Equal windows at separated epochs

Failure of the exponential summability test gives arbitrarily late, arbitrarily
large families of equal minima. The lower bound survives a prescribed prefix
and spacing larger than the common length. This works even for schedules
with isolated short windows.
-/

open Finset Filter Topology

noncomputable section

namespace SliceWindows

def Spaced (g : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i + g < j

theorem select_mod_class {s : Finset ℕ} {g : ℕ} {K : ℝ}
    (h : ((g : ℝ) + 1) * K < s.card) :
    ∃ t : Finset ℕ, t ⊆ s ∧ Spaced g t ∧ K < t.card := by
  have hmap : ∀ j ∈ s, j % (g+1) ∈ range (g+1) :=
    fun j _ => mem_range.mpr (Nat.mod_lt j (by omega))
  have hsum : ∑ _r ∈ range (g+1), K <
      ∑ r ∈ range (g+1), ∑ _j ∈ s with _j % (g+1) = r, (1 : ℝ) := by
    rw [sum_fiberwise_of_maps_to hmap]
    simpa using h
  obtain ⟨r,_,hr⟩ := exists_lt_of_sum_lt hsum
  refine ⟨s.filter (fun j => j % (g+1) = r), filter_subset _ _, ?_, by simpa using hr⟩
  intro i hi j hj hij
  have he : Nat.ModEq (g+1) j i :=
    (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  by_contra! hji
  exact (not_le_of_gt hij) (he.le_of_lt_add (by omega))

variable {b w : ℕ → ℕ}

theorem EpochMin.tendsto (he : EpochMin w b) (hw : Tendsto w atTop atTop) :
    Tendsto b atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro m
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw.eventually (eventually_ge_atTop m))
  filter_upwards [eventually_ge_atTop N] with j hj
  obtain ⟨n,hn,_,hb⟩ := he.attained j
  rw [← hb]
  exact hN n (le_trans hj (le_trans Nat.lt_two_pow_self.le hn))

theorem fail_large_levels (hf : ¬Admissible b) :
    ∃ a : ℝ, 0 < a ∧ ∀ C : ℝ, 0 ≤ C →
    ∃ (m : ℕ) (s : Finset ℕ), (∀ j ∈ s, b j = m) ∧ C * Real.exp (a * m) < s.card := by
  have h : ¬LevelThin b := fun ht => hf ht.admissible
  unfold LevelThin at h
  push Not at h
  exact h

lemma spacing_cost {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ((m : ℝ)+1) * Real.exp (a/2 * m) ≤
    (1 + 2/a) * Real.exp (a*m) := by
  have h1 : (m : ℝ)+1 ≤ (1+2/a) * Real.exp (a/2 * m) := by
    calc
      _ ≤ (1+2/a) * (a/2 * m + 1) := by
        field_simp
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) * a^2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem fail_spaced_levels (hf : ¬Admissible b) (ht : Tendsto b atTop atTop) :
    ∃ a : ℝ, 0 < a ∧ ∀ (N M : ℕ) (C : ℝ), 0 ≤ C →
    ∃ (m : ℕ) (s : Finset ℕ), M ≤ m ∧ (∀ j ∈ s, N ≤ j ∧ b j = m) ∧
      Spaced m s ∧ C * Real.exp (a*m) < s.card := by
  obtain ⟨a,ha,hf'⟩ := fail_large_levels hf
  refine ⟨a/2, by linarith, ?_⟩
  intro N M C hC
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop M))
  let R := max N K
  obtain ⟨m,s,hs,hbig⟩ := hf' (C * (1+2/a) + R) (by positivity)
  have hcut : (s.card : ℝ) ≤ ((s \ range R).card : ℝ) + R := by
    have h0 : s.card ≤ (s \ range R).card + (range R).card :=
      card_le_card_sdiff_add_card
    rw [card_range] at h0
    exact_mod_cast h0
  have hx : (1 : ℝ) ≤ Real.exp (a*m) := Real.one_le_exp_iff.mpr (by positivity)
  have hgap : ((m : ℝ)+1) * (C * Real.exp (a/2*m)) < (s \ range R).card := by
    have hp := mul_le_mul_of_nonneg_left (spacing_cost ha m) hC
    have hr := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ R by positivity)
    linarith
  obtain ⟨t,hts,hsp,hcard⟩ := select_mod_class hgap
  have hte : ∀ j ∈ t, R ≤ j ∧ b j = m := by
    intro j hj
    have h := mem_sdiff.mp (hts hj)
    exact ⟨Nat.le_of_not_lt (mt mem_range.mpr h.2), hs j h.1⟩
  have hpos : (0 : ℝ) < t.card :=
    lt_of_le_of_lt (by positivity) hcard
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by exact_mod_cast hpos)
  refine ⟨m,t,?_,fun j hj => ⟨le_trans (le_max_left _ _) (hte j hj).1, (hte j hj).2⟩,
    hsp,hcard⟩
  rw [← (hte i hi).2]
  exact hK i (le_trans (le_max_right _ _) (hte i hi).1)

end SliceWindows
