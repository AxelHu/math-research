import FiniteHeightGrids.Moments

/-!
A contact is an assignment at the allowed maximum. If an average of
two assignment vectors is a contact, strict convexity gives equality
of the vectors. Exchanging a single row then proves agreement of
each row contribution, including when some entries vanish.
-/

noncomputable section
namespace FiniteHeightGrids

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {a : R → I → ℝ} {s t : R → I} {q C : ℝ}

def take (a : R → I → ℝ) (s : R → I) (r : R) (i : I) :=
  if s r = i then a r i else 0

def assign (a : R → I → ℝ) (s : R → I) (i : I) := ∑ r, take a s r i

def expense (q : ℝ) (x : I → ℝ) := moment q (fun _ => 1) x

def bounded (q C : ℝ) (a : R → I → ℝ) : Prop :=
  ∀ s, expense q (assign a s) ≤ C

def average (a : R → I → ℝ) (s t : R → I) :=
  mix (1/2) (1/2) (assign a s) (assign a t)

omit [Fintype I] in
theorem assign_nonneg (ha : ∀ r i, 0 ≤ a r i) (s : R → I) (i : I) :
    0 ≤ assign a s i := by
  refine Finset.sum_nonneg fun r _ => ?_
  unfold take
  split
  · exact ha r i
  · exact le_rfl

theorem average_le (hq : 1 < q) (ha : ∀ r i, 0 ≤ a r i)
    (hc : bounded q C a) (s t : R → I) : expense q (average a s t) ≤ C := by
  have h := moment_mix hq (fun _ : I => zero_lt_one)
    (assign_nonneg ha s) (assign_nonneg ha t)
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  unfold expense average
  apply h.trans
  have hs := hc s
  have ht := hc t
  unfold expense at hs ht
  linarith

theorem contact_vectors (hq : 1 < q) (ha : ∀ r i, 0 ≤ a r i)
    (hc : bounded q C a) (he : expense q (average a s t) = C) :
    assign a s = assign a t := by
  by_contra hn
  have h := moment_mix_strict hq (fun _ : I => zero_lt_one)
    (assign_nonneg ha s) (assign_nonneg ha t) hn
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have hs := hc s
  have ht := hc t
  unfold expense at hs ht he
  unfold average at he
  linarith

section Exchange
variable [DecidableEq R]

def switch (r : R) (s t : R → I) (u : R) := if u = r then t r else s u

omit [Fintype I] in
theorem switch_vector (a : R → I → ℝ) (s t : R → I) (r : R) (i : I) :
    assign a (switch r s t) i - assign a s i = take a t r i - take a s r i := by
  rw [assign,assign,← Finset.sum_sub_distrib,Finset.sum_eq_single r]
  · simp only [take,switch,if_true]
  · intro u _ hu
    simp [take,switch,hu]
  · simp

omit [Fintype I] in
theorem switch_average (a : R → I → ℝ) (s t : R → I) (r : R) :
    average a (switch r s t) (switch r t s) = average a s t := by
  ext i
  simp only [average,mix]
  linarith only [switch_vector a s t r i,switch_vector a t s r i]

end Exchange

theorem contact_rows (hq : 1 < q) (ha : ∀ r i, 0 ≤ a r i)
    (hc : bounded q C a) (he : expense q (average a s t) = C)
    (r : R) (i : I) : take a s r i = take a t r i := by
  classical
  have h := contact_vectors hq ha hc he
  have he' : expense q (average a (switch r s t) (switch r t s)) = C := by
    rw [switch_average,he]
  have h' := contact_vectors hq ha hc he'
  linarith only [congrFun h i,congrFun h' i,switch_vector a s t r i,switch_vector a t s r i]

end FiniteHeightGrids
