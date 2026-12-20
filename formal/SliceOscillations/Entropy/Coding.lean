import SliceOscillations.Entropy.Budget

/-! Equal words force pointwise closeness. Along each residue class the
geometric error is at most the two carried lengths plus one quantization error. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Coding

open Set Function Filter Topology Metric
open scoped NNReal ENNReal

variable {Q A : Type*} [PseudoMetricSpace Q]

def letter (f : Q → A) (u : ℕ → Q) (k : ℕ) (δ : ℝ) (i : ℕ) :=
  if Drift.cost u k δ i = 0 then none else some (f (u i))

def word (f : Q → A) (u : ℕ → Q) (k n : ℕ) (δ : ℝ) :=
  fun i : Fin n => letter f u k δ i

def charge (a : Option A) : ℝ := if a.isSome then 1 else 0

theorem charge_eq (f : Q → A) (u : ℕ → Q) (k : ℕ) (δ : ℝ) (i : ℕ) :
    charge (letter f u k δ i) = Drift.cost u k δ i := by
  unfold letter Drift.cost
  split <;> simp [charge]

theorem sum_eq (f : Q → A) (u : ℕ → Q) (k n : ℕ) (δ : ℝ) :
    (∑ i, charge (word f u k n δ i)) = ∑ i ∈ Finset.range n, Drift.cost u k δ i := by
  simp only [word,charge_eq,Fin.sum_univ_eq_sum_range]

theorem no_reset {u : ℕ → Q} {k i : ℕ} {δ : ℝ} (h : Drift.cost u k δ i = 0) :
    k+1 ≤ i ∧ Drift.carry u k δ i =
      Drift.carry u k δ (i-(k+1)) + dist (u (i-(k+1))) (u i) := by
  unfold Drift.cost at h
  split at h
  · rename_i a
    refine ⟨a.1,?_⟩
    rw [Drift.carry,dif_pos a.1]
    exact if_pos a.2
  norm_num at h

variable {u v : ℕ → Q} {f : Q → A} {k n : ℕ} {δ : ℝ}

theorem error (a : 0 < δ) (b : ∀ i j, f (u i) = f (v j) → dist (u i) (v j) ≤ δ)
    (h : word f u k n δ = word f v k n δ) (i : ℕ) (t : i < n) :
    dist (u i) (v i) ≤ δ + Drift.carry u k δ i + Drift.carry v k δ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e : letter f u k δ i = letter f v k δ i := congrFun h ⟨i,t⟩
    unfold letter at e
    split_ifs at e with c d d
    · obtain ⟨r,s⟩ := no_reset c
      obtain ⟨_,w⟩ := no_reset d
      let j := i-(k+1)
      have q : j < i := by unfold j; omega
      rw [s,w]
      have z := dist_triangle (u i) (u j) (v i)
      rw [dist_comm (u i) (u j)] at z
      linarith [ih j q (q.trans t),dist_triangle (u j) (v j) (v i)]
    exact (b i i (Option.some.inj e)).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (Drift.bounds u k i a).1) (Drift.bounds v k i a).1)

theorem close (a : 0 < δ) (b : ∀ i j, f (u i) = f (v j) → dist (u i) (v j) ≤ δ)
    (h : word f u k n δ = word f v k n δ) (i : ℕ) (t : i < n) :
    dist (u i) (v i) < 3*δ := by
  linarith [error a b h i t,(Drift.bounds u k i a).2,(Drift.bounds v k i a).2]

end SliceOscillations.Entropy.Coding
