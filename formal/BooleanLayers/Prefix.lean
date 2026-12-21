import BooleanLayers.Table

/-! Prefix masses and the atom straddling a prescribed mass. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι)

def before (i : ι) := ∑ j, if j < i then T.p j else 0

def ending (i : ι) := T.before i + T.p i

def initial (i : ι) := univ.filter (fun j => j ≤ i)

theorem ending_sum (i : ι) : T.ending i = ∑ j, if j ≤ i then T.p j else 0 := by
  have he : (∑ j, if j = i then T.p j else 0) = T.p i := by simp
  unfold ending before
  rw [← he, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h|rfl|h
  · simp [h,h.ne,h.le]
  · simp
  · simp [h.not_ge,h.not_gt,h.ne']

theorem initial_size (i : ι) : T.size (initial i) = T.ending i := by
  simp [size,selected,initial,T.ending_sum]

theorem initial_nonempty (i : ι) : (initial i).Nonempty := ⟨i,by simp [initial]⟩

theorem ending_pos (i : ι) : 0 < T.ending i := by
  rw [← T.initial_size]
  exact T.size_pos (initial_nonempty i)

theorem ending_le (i : ι) : T.ending i ≤ 1 := by
  rw [← T.initial_size]
  exact T.size_le _

theorem before_nonneg (i : ι) : 0 ≤ T.before i := by
  apply sum_nonneg
  intro j _
  split
  · exact (T.pos j).le
  · exact le_rfl

theorem ending_before {i j : ι} (h : i < j) : T.ending i ≤ T.before j := by
  rw [T.ending_sum]
  apply sum_le_sum
  intro k _
  by_cases hk : k ≤ i
  · simp [hk,hk.trans_lt h]
  · rw [if_neg hk]
    split
    · exact (T.pos k).le
    · exact le_rfl

theorem end_strict (i : ι) : T.ending i * T.w i < 1 := by
  have h (j : ι) : (if j ≤ i then T.p j else 0) * T.w i ≤ T.p j*T.w j := by
    split
    · next hj => exact mul_le_mul_of_nonneg_left (T.antitone hj) (T.pos j).le
    · rw [zero_mul]
      exact (mul_pos (T.pos j) (T.positive j)).le
  rw [T.ending_sum, sum_mul, ← T.total]
  apply sum_lt_sum (fun j _ => h j)
  obtain ⟨j,hj⟩ := T.differs i
  refine ⟨j,mem_univ _,?_⟩
  split
  · next he => exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (T.antitone he) hj.symm) (T.pos j)
  · rw [zero_mul]
    exact mul_pos (T.pos j) (T.positive j)

theorem before_cases (i : ι) :
    T.before i = 0 ∨ ∃ j, j < i ∧ T.ending j = T.before i := by
  let s := univ.filter (fun j => j < i)
  have hs (j : ι) : j ∈ s ↔ j < i := by simp [s]
  by_cases h : s.Nonempty
  · let j := s.max' h
    have hj := (hs j).mp (max'_mem _ h)
    refine Or.inr ⟨j,hj,?_⟩
    rw [T.ending_sum]
    apply sum_congr rfl
    intro k _
    have he : k ≤ j ↔ k < i := ⟨fun hk => hk.trans_lt hj,
        fun hk => le_max' s k ((hs k).mpr hk)⟩
    simp only [he]
  · left
    apply sum_eq_zero
    intro j _
    exact if_neg (fun hj => h ⟨j,(hs j).mpr hj⟩)

theorem top_exists : ∃ i, T.ending i = 1 := by
  obtain ⟨a,_,_⟩ := T.varying
  have hu : (univ : Finset ι).Nonempty := ⟨a,mem_univ a⟩
  let i := (univ : Finset ι).max' hu
  refine ⟨i, ?_⟩
  have h (j : ι) : j ≤ i := le_max' _ _ (mem_univ j)
  rw [T.ending_sum]
  simp [h,T.mass]

theorem straddling {P : ℝ} (hp : 0 < P) (hp' : P ≤ 1) :
    ∃ i, T.before i < P ∧ P ≤ T.ending i := by
  let s := univ.filter (fun i => P ≤ T.ending i)
  have hs (i : ι) : i ∈ s ↔ P ≤ T.ending i := by simp [s]
  obtain ⟨a,ha⟩ := T.top_exists
  have hu : s.Nonempty := ⟨a,(hs a).mpr (ha.symm ▸ hp')⟩
  let i := s.min' hu
  refine ⟨i,?_,(hs i).mp (min'_mem _ hu)⟩
  rcases T.before_cases i with h|⟨j,hj,he⟩
  · rw [h]
    exact hp
  · rw [← he]
    exact lt_of_not_ge (fun he' => hj.not_ge (min'_le _ _ ((hs _).mpr he')))

end BooleanLayers.Table
