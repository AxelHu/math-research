import OneStatePair.MeanLength

/-!
# How much of the sample can still force a family?

A refinement of Corollary 7.2. At a fixed deletion budget, a positive
fraction of the original letters lies in long rows with a uniform
survival margin. Each such row individually supplies all the tests.
The size of a row is measured before any deletions.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {J I : Type*} {b : I → Sample J} {l : Filter I}
variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Sample

/-- Fraction of the original letter mass carried by indices satisfying `P`. -/
def portion (a : Sample J) (P : J → Prop) : ℝ :=
  (∑ j ∈ a.indices, if P j then a.weight j * a.size j else 0) / a.total

theorem portion_witness (a : Sample J) {P : J → Prop} (large : 0 < a.portion P) :
    ∃ j ∈ a.indices, P j := by
  by_contra! fail
  have zero : a.portion P = 0 := by
    unfold portion
    rw [Finset.sum_eq_zero,zero_div]
    exact fun j hj => if_neg (fail j hj)
  exact large.ne' zero

/-- Markov's inequality with the cost of the rows shorter than `N`.
The loss can depend on the index, including at repeated lengths. -/
theorem portion_lower (a : Sample J) (pos : 0 < a.total)
    {loss : J → ℝ} (nn : ∀ j, 0 ≤ loss j) {δ r : ℝ}
    (budget : a.deleted loss ≤ δ) (hr : 0 < r)
    (N : ℕ) {P : J → Prop}
    (test : ∀ j ∈ a.indices, 0 < a.weight j → N ≤ a.size j → loss j < r → P j) :
    1 - δ/r - a.density * (N-1 : ℕ) ≤ a.portion P := by
  have each (j : J) (hj : j ∈ a.indices) :
      a.weight j * a.size j ≤
        (if P j then a.weight j * a.size j else 0) +
          a.weight j * a.size j * loss j / r + a.weight j * (N-1 : ℕ) := by
    rcases (a.nonneg j hj).eq_or_lt with zero | w
    · simp [← zero]
    have hw := mul_nonneg w.le (Nat.cast_nonneg (α := ℝ) (a.size j))
    have cost := div_nonneg (mul_nonneg hw (nn j)) hr.le
    have short := mul_nonneg w.le (Nat.cast_nonneg (α := ℝ) (N-1))
    by_cases yes : P j
    · rw [if_pos yes]
      exact (le_add_of_nonneg_right cost).trans (le_add_of_nonneg_right short)
    rw [if_neg yes,zero_add]
    by_cases big : N ≤ a.size j
    · have bad : r ≤ loss j := le_of_not_gt fun lt => yes (test j hj w big lt)
      exact le_add_of_le_of_nonneg ((le_div_iff₀ hr).mpr
        (mul_le_mul_of_nonneg_left bad hw)) short
    have le : a.size j ≤ N-1 := by omega
    exact le_add_of_nonneg_of_le cost (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) w.le)
  have sum := div_le_div_of_nonneg_right (Finset.sum_le_sum each) pos.le
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.sum_mul,add_div,add_div] at sum
  change a.total / a.total ≤ a.portion P +
    (∑ j ∈ a.indices, a.weight j * a.size j * loss j) / r / a.total +
    a.words * (↑(N-1 : ℕ)) / a.total at sum
  rw [div_self pos.ne',div_right_comm _ r,← div_mul_eq_mul_div] at sum
  change 1 ≤ a.portion P + a.deleted loss / r + a.density * (N-1 : ℕ) at sum
  linarith only [sum,div_le_div_of_nonneg_right budget hr.le]

end Sample

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {D : ℝ}

/-- In a strict extension of the base family the score assumption
already forbids deletion of an entire population of words. -/
theorem deletion_lt_one (hs : s ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T < V) {δ : ℝ}
    (thin : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1) :
    δ < 1 := by
  have rank : (height s T : ℝ) + 1 ≤ height s V := by
    exact_mod_cast Nat.succ_le_of_lt (height_strict hs tv)
  have ft : D ≤ value s T T := least.2 ⟨T,le_rfl,rfl⟩
  have upper : (S.scheme T).rate ≤ symbol A :=
    ((S.scheme T).at_most (by decide : 0 < 1)).trans (limited _ _ (by decide : 0 < 1))
  have fp := (factor_pos p S).le
  rw [value_eq] at ft
  rw [value_eq,mul_div_assoc,← symbol_factor] at thin
  by_contra! large
  have raised := mul_le_mul_of_nonneg_right large (mul_nonneg (symbol_nn A) fp)
  linarith only [thin,rank,ft,raised,mul_le_mul_of_nonneg_right upper fp,
    mul_nonneg (rate_nn (S.scheme V)) fp]

omit [Nonempty A] in
/-- The base family always has the empty witness, even if nothing remains. -/
theorem forced_self (s : ℕ) (T : Candidate p S) (m : ℕ) (B : Set (Path A)) :
    forced s T T m B := by
  refine ⟨∅,by simp,by simp,⟨le_rfl,by simp⟩,?_⟩
  exact fun _ h => h.1


omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
/-- At budget one the deletion of the entire path space costs exactly one. -/
theorem Sample.erase_all (a : Sample J) (ok : a.Valid p s t) :
    a.deleted (fun j => fraction p s t (a.size j) Set.univ) = 1 := by
  have each (j : J) (hj : j ∈ a.indices) :
      a.weight j * a.size j * fraction p s t (a.size j) Set.univ =
        a.weight j * a.size j := by
    rcases (a.nonneg j hj).eq_or_lt with z|w
    · simp [← z]
    rw [fraction,inter_univ]
    change _ * (mass p s t (a.size j) / mass p s t (a.size j)) = _
    rw [div_self (ok.live j hj w).2.ne',mul_one]
  rw [Sample.deleted,Finset.sum_congr rfl each]
  exact div_self ok.positive.ne'

/-- In one usable row, a strict fraction of the original mass remains
and at most the rank increase many surviving tests force the target. -/
def usable (a : Sample J) (s t : ℕ) (T V : Candidate p S)
    (M : ℕ) (η : ℝ) (B : J → Set (Path A)) (j : J) :=
  0 < a.weight j ∧ M ≤ a.size j ∧ 0 < mass p s t (a.size j) ∧
    0 < p.μ.real (edge p s t (a.size j) \ B j) ∧
    η * mass p s t (a.size j) < p.μ.real (edge p s t (a.size j) \ B j) ∧
    forced s T V (a.size j) ((edge p s t (a.size j))ᶜ ∪ B j)

/-- A finite bound with an unspecified starting length. The threshold r
is a per-row loss threshold. The global budget δ is charged by letters. -/
theorem usable_portion (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V) {r η : ℝ} (pr : 0 < r)
    (thin : value s T V + r * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1)
    (keep : 0 ≤ η) (margin : r ≤ 1-η) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ ∀ (a : Sample J), a.Valid p s t →
      ∀ B : J → Set (Path A), (∀ j, MeasurableSet (B j)) →
        ∀ δ : ℝ, a.deleted (fun j => fraction p s t (a.size j) (B j)) ≤ δ →
        1 - δ/r - a.density * (N-1 : ℕ) ≤ a.portion (usable a s t T V M η B) := by
  have enough := Rows.robust hs ht least tv thin
  obtain ⟨K,all⟩ := eventually_atTop.mp (eventually_inf_principal.mp enough)
  refine ⟨max K M,le_max_right _ _,?_⟩
  intro a valid B measurable δ budget
  apply a.portion_lower valid.positive (fun _ => div_nonneg measureReal_nonneg
    measureReal_nonneg) budget pr
  intro j hj positive big small
  have live := (valid.live j hj positive).2
  obtain ⟨k,m⟩ := max_le_iff.mp big
  have removed : p.μ.real (edge p s t (a.size j) ∩ B j) < r * mass p s t (a.size j) :=
    (div_lt_iff₀ live).mp small
  have split : p.μ.real (edge p s t (a.size j) ∩ B j) +
      p.μ.real (edge p s t (a.size j) \ B j) = mass p s t (a.size j) :=
    measureReal_inter_add_diff (measurable j)
  have le := mul_le_mul_of_nonneg_right margin live.le
  have retained : η * mass p s t (a.size j) < p.μ.real (edge p s t (a.size j) \ B j) := by
    linarith only [le,removed,split]
  exact ⟨positive,m,live,(mul_nonneg keep live.le).trans_lt retained,retained,
    all _ k live (B j) (measurable j) removed.le⟩

/-- The uniform threshold for the fraction of usable letters can be
chosen before the required minimum length M or any deletion is given. -/
theorem Long.positive_rows (h : Long b p s t l) (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V) {δ η : ℝ} (nn : 0 ≤ δ)
    (thin : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1)
    (keep : 0 ≤ η) (margin : η < 1-δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ M : ℕ, ∀ᶠ i in l,
      ∀ B : J → Set (Path A), (∀ j, MeasurableSet (B j)) →
      (b i).deleted (fun j => fraction p s t ((b i).size j) (B j)) ≤ δ →
      γ < (b i).portion (usable (b i) s t T V M η B) ∧
        ∃ j ∈ (b i).indices, usable (b i) s t T V M η B j := by
  let price (r : ℝ) := value s T V + r * Real.log (Fintype.card A) / Trip.chi p S.ρ
  have cont : Continuous price := by
    unfold price
    exact continuous_const.add ((continuous_id.mul continuous_const).div_const _)
  have lim : Tendsto price (𝓝[>] δ) (𝓝 (price δ)) := cont.continuousWithinAt
  have room : ∀ᶠ r : ℝ in 𝓝[>] δ, r < 1-η :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show δ < 1-η by linarith only [margin]))
  obtain ⟨r,cheap,small,grow⟩ := ((lim.eventually_lt_const thin).and
    (room.and (show ∀ᶠ r : ℝ in 𝓝[>] δ, δ < r from self_mem_nhdsWithin))).exists
  have pr := nn.trans_lt grow
  have pg := half_pos (sub_pos.mpr ((div_lt_one pr).mpr grow))
  refine ⟨_,pg,?_⟩
  intro M
  obtain ⟨N,_,all⟩ := usable_portion (J := J) hs ht least tv pr cheap keep small.le M
  have tail := (h.sparse.mul_const (↑(N-1 : ℕ))).eventually_lt_const
    (show 0 * (↑(N-1 : ℕ) : ℝ) < (1-δ/r)/2 by simpa only [zero_mul] using pg)
  filter_upwards [h.valid,tail] with i valid late
  intro B measurable budget
  have lower := all (b i) valid B measurable δ budget
  have claim : (1-δ/r)/2 < (b i).portion (usable (b i) s t T V M η B) := by
    linarith only [lower,late]
  exact ⟨claim,(b i).portion_witness (pg.trans claim)⟩

/-! Direct specialization of the score test. Here the reader supplies no
extra assumption about the size of the deletion budget. -/
theorem Long.strict_extension (h : Long b p s t l) (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T < V) {δ : ℝ} (nn : 0 ≤ δ)
    (thin : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ M : ℕ, ∀ᶠ i in l,
      ∀ B : J → Set (Path A), (∀ j, MeasurableSet (B j)) →
      (b i).deleted (fun j => fraction p s t ((b i).size j) (B j)) ≤ δ →
      γ < (b i).portion (usable (b i) s t T V M 0 B) ∧
        ∃ j ∈ (b i).indices, usable (b i) s t T V M 0 B j :=
  h.positive_rows hs ht least tv.le nn thin le_rfl
    (sub_pos.mpr (deletion_lt_one hs least tv thin))

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end
