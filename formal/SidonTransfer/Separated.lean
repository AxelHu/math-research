import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! Deterministic dyadic-shell thinning from the original transfer proof. -/
namespace SidonTransfer.Separated
variable (s : ℕ → ℕ)

/-- First choose the heavier of the two shells, breaking ties to the left. -/
def winner (k : ℕ) := if s (2*k) < s (2*k+1) then 2*k+1 else 2*k

lemma bounds (k : ℕ) : 2*k ≤ winner s k ∧ winner s k ≤ 2*k+1 := by
  unfold winner; split <;> omega

lemma mono {k l : ℕ} (h : k < l) : winner s k < winner s l := by
  have := bounds s k; have := bounds s l; omega

lemma adjacent_iff {k l : ℕ} (h : winner s k + 1 = winner s l) :
    l = k+1 ∧ winner s k = 2*k+1 ∧ winner s l = 2*l := by
  have hkl : k < l := by
    by_contra hn
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hn) with hh|rfl
    · have hh' := mono s hh; omega
    · omega
  have := bounds s k; have := bounds s l; omega

lemma major (n : ℕ) : s n ≤ s (winner s (n/2)) := by
  have q : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  unfold winner; split <;> rcases q with h|h <;> nth_rw 1 [h] <;> omega

/-- An isolated winner partners with itself; adjacent winners partner each other. -/
def partner (k : ℕ) : ℕ :=
  if 0 < k ∧ winner s (k-1)+1 = winner s k then k-1
  else if winner s k+1 = winner s (k+1) then k+1 else k

lemma pair {k l : ℕ} (h : winner s k+1 = winner s l) :
    partner s k = l ∧ partner s l = k := by
  obtain ⟨rfl,hwk,hwk'⟩ := adjacent_iff s h
  have hno : ¬(0 < k ∧ winner s (k-1)+1 = winner s k) := by
    rintro ⟨_,e⟩
    have e' := (adjacent_iff s e).2.2
    omega
  simp [partner,hno,h]

lemma partner_cases (k : ℕ) : partner s k = k ∨
    winner s (partner s k)+1 = winner s k ∨ winner s k+1 = winner s (partner s k) := by
  unfold partner; split <;> rename_i h
  · exact Or.inr (Or.inl h.2)
  · split <;> simp_all

lemma invol (k : ℕ) : partner s (partner s k) = k := by
  rcases partner_cases s k with h|h|h
  · rw [h,h]
  · exact (pair s h).1
  · exact (pair s h).2

/-- The surviving pair winner maximises weight, with consistent tie-breaking. -/
def pick (k : ℕ) : ℕ :=
  if s (winner s (partner s k)) < s (winner s k) ∨
    (s (winner s (partner s k)) = s (winner s k) ∧ k ≤ partner s k)
  then k else partner s k

lemma pick_self_or (k : ℕ) : pick s k = k ∨ pick s k = partner s k := by
  unfold pick; split <;> simp

lemma pick_major (k : ℕ) : s (winner s k) ≤ s (winner s (pick s k)) := by
  unfold pick; split <;> omega

lemma pick_partner (k : ℕ) : pick s (partner s k) = pick s k := by
  simp only [pick,invol]
  split <;> split <;> omega

lemma stable (k : ℕ) : pick s (pick s k) = pick s k := by
  rcases pick_self_or s k with h|h
  · rw [h,h]
  · rw [h,pick_partner,h]

def target (n : ℕ) := winner s (pick s (n/2))
lemma target_major (n : ℕ) : s n ≤ s (target s n) := (major s n).trans (pick_major s _)

lemma target_close (n : ℕ) : target s n ≤ n+2 ∧ n ≤ target s n+2 := by
  have b := bounds s (n/2)
  rcases pick_self_or s (n/2) with hk|hk
  · simp only [target,hk]; omega
  · simp only [target,hk]
    rcases partner_cases s (n/2) with h|h|h
    · rw [h]; omega
    · omega
    · omega

lemma target_gap {n m : ℕ} (hlt : target s n < target s m) :
    target s n + 2 ≤ target s m := by
  by_contra hf
  have e : winner s (pick s (n/2))+1 = winner s (pick s (m/2)) := by
    change winner s (pick s (n/2)) < winner s (pick s (m/2)) at hlt
    change ¬(winner s (pick s (n/2))+2 ≤ winner s (pick s (m/2))) at hf
    omega
  have hp := (pair s e).1
  have z := pick_partner s (pick s (n/2))
  rw [hp,stable,stable] at z
  simp [target,z] at hlt


theorem fiber_four (A : Finset ℕ) (j : ℕ) : (A.filter (fun n => target s n = j)).card ≤ 4 := by
  let k := j/2
  let p := partner s k
  apply le_trans (Finset.card_le_card (t := {2*k,2*k+1,2*p,2*p+1}) ?_) Finset.card_le_four
  intro n hn
  have h := (Finset.mem_filter.mp hn).2
  have b := bounds s (pick s (n/2))
  change winner s (pick s (n/2)) = j at h
  rw [h] at b
  have e : pick s (n/2) = k := by dsimp [k]; omega
  have a : n/2 = k ∨ n/2 = p := by
    rcases pick_self_or s (n/2) with hn|hn
    · exact Or.inl (hn.symm.trans e)
    · apply Or.inr
      change n/2 = partner s k
      rw [← e,hn,invol]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

/-- Exact original shell weight coverage, with no density assumptions. -/
theorem coverage (A : Finset ℕ) :
    ∑ n ∈ A, s n ≤ 4 * ∑ j ∈ A.image (target s), s j := by
  classical
  calc
    _ = ∑ j ∈ A.image (target s), ∑ n ∈ A.filter (fun n => target s n = j), s n :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hn => Finset.mem_image_of_mem (target s) hn) s).symm
    _ ≤ ∑ j ∈ A.image (target s), (4*s j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ _n ∈ A.filter (fun n => target s n = j), s j := by
          apply Finset.sum_le_sum
          intro n hn
          exact (Finset.mem_filter.mp hn).2 ▸ target_major s n
        _ = (A.filter (fun n => target s n = j)).card * s j := by simp
        _ ≤ 4*s j := Nat.mul_le_mul_right _ (fiber_four s A j)
    _ = _ := by rw [Finset.mul_sum]

/-- For a prefix through n, all selected shells occur by n+2.
The target indices globally have gaps at least two. -/
theorem prefix_coverage (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), s i ≤ 4*∑ j ∈
        (Finset.range (n+3)).filter (fun j => ∃ i ≤ n, target s i = j), s j := by
  classical
  convert coverage s (Finset.range (n+1)) using 3
  ext j
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨_,i,hi,rfl⟩
    exact ⟨i,by omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have := (target_close s i).1
    exact ⟨by omega,i,by omega,rfl⟩

end SidonTransfer.Separated
