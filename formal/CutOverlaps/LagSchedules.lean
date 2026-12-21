import CutOverlaps.LagUniform

/-! The sampling rule only needs an upper bound for
joint inclusion at two distinct positions. Individual
inclusion probabilities need not be specified. -/

noncomputable section
open Finset
namespace CutOverlaps.Lags

structure Schedule (Ω : Type*) [Fintype Ω] (N n m : ℕ) where
  prob : Ω → ℝ
  nn : ∀ u, 0 ≤ prob u
  total : ∑ u, prob u = 1
  starts : Ω → Finset ℕ
  inside : ∀ u, starts u ⊆ range N
  size : ∀ u, (starts u).card = m
  sparse : ∀ i j, i < j →
    (∑ u, if i ∈ starts u ∧ j ∈ starts u then prob u else 0) ≤ 1/((n:ℝ)*n)

def later (S : Finset ℕ) (i : ℕ) := S.filter (fun j => i < j)

def crowd (S : Finset ℕ) (C : ℕ → ℕ → ℝ) := ∑ i ∈ S, ∑ j ∈ after S i, C i j

def off (N : ℕ) (S : Finset ℕ) (C : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ later (range N) i, if i ∈ S ∧ j ∈ S then C i j else 0

variable {S : Finset ℕ} {N i : ℕ}

theorem split_at (hi : i ∈ S) :
    after S i = insert i (later S i) := by
  ext j
  simp only [after,later,mem_filter,mem_insert]
  constructor
  · rintro ⟨mem,ge⟩
    rcases ge.eq_or_lt with eq|lt
    · exact Or.inl eq.symm
    exact Or.inr ⟨mem,lt⟩
  rintro (rfl|⟨mem,lt⟩)
  · exact ⟨hi,le_rfl⟩
  exact ⟨mem,lt.le⟩

theorem all_off (sub : S ⊆ range N) (C : ℕ → ℕ → ℝ) :
    off N S C = ∑ i ∈ S, ∑ j ∈ later S i, C i j := by
  have same : (range N).filter (· ∈ S) = S := by
    ext j
    exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  unfold off
  have eq := sum_filter (s := range N) (p := fun i => i ∈ S)
    (f := fun i => ∑ j ∈ later S i, C i j)
  rw [same] at eq
  rw [eq]
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi,true_and,if_true,←sum_filter]
    congr 1
    ext j
    simp only [later,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  simp [hi]

theorem separate (sub : S ⊆ range N) (C : ℕ → ℕ → ℝ) :
    crowd S C = (∑ i ∈ S, C i i) + off N S C := by
  rw [crowd,all_off sub,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [split_at hi,sum_insert (by simp [later])]

end CutOverlaps.Lags
