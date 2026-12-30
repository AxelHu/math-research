module
public import RankTransport.Matching
public import RankTransport.Push
public import RankTransport.Generating

/-!
# From rank witnesses to all joint success inequalities

Both laws live on an arbitrary finite space. Only the scalar observations
are required to have an independent-sum model under the reference law.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open PhasePrices.SquareRepair

/-- Scalar observation data, the tested law and its independent-input
comparison. Errors may be overestimates, masses may be underestimates. -/
structure Comparison (K Ω R C : Type*) [Field K] [Fintype Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (Y : J → Type*) [∀ j, Fintype (Y j)] where
  μ : Ω → ℝ
  ν : Ω → ℝ
  P : (j : J) → Y j → ℝ
  obs : Ω → R → K
  target : R → K
  f : (j : J) → Y j → R → K
  h : R → K
  slot : C → J
  u : (c : C) → Y (slot c)
  v : (c : C) → Y (slot c)
  b : R → ℝ
  s : C → ℝ
  μ_nn : ∀ x, 0 ≤ μ x
  μ_total : ∑ x, μ x = 1
  ν_nn : ∀ x, 0 ≤ ν x
  p_nn : ∀ j y, 0 ≤ P j y
  p_total : ∀ j, ∑ y, P j y = 1
  push : ∀ F : (R → K) → ℝ,
    (∑ x, ν x * F (obs x)) =
      ∑ y : (j : J) → Y j, massAt P y * F (h + ∑ j, f j (y j))
  error : ∀ r, (∑ x, if obs x r = target r then 0 else μ x) ≤ b r
  at_u : ∀ c, s c ≤ P (slot c) (u c)
  at_v : ∀ c, s c ≤ P (slot c) (v c)
  different : ∀ c, u c ≠ v c

namespace Comparison

variable {K Ω R C J : Type*} [Field K] [Fintype Ω] [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

variable (L : Comparison K Ω R C Y)

def matrix : Matrix R C K :=
  Matrix.of fun r c => L.f (L.slot c) (L.v c) r - L.f (L.slot c) (L.u c) r

def good (x : Ω) (r : R) := L.obs x r = L.target r

def q := (affinity L.μ L.ν) ^ 2

lemma b_nn (r : R) : 0 ≤ L.b r := by
  refine le_trans (sum_nonneg fun x _ => ?_) (L.error r)
  split
  · exact le_rfl
  · exact L.μ_nn _

lemma s_bound (c : C) : L.s c ≤ 1 / 2 := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg (f := L.P (L.slot c))
    (subset_univ ({L.u c,L.v c} : Finset (Y (L.slot c)))) (fun x _ _ => L.p_nn _ _)
  rw [sum_pair (L.different c), L.p_total] at h
  linarith [L.at_u c,L.at_v c]

variable [Fintype R] [Fintype C]

def score := strength L.matrix L.b L.s

def project (S : Finset R) (j : J) (y : Y j) (r : S) := L.f j y r.val

def goal (S : Finset R) (r : S) := L.target r.val - L.h r.val

omit [Fintype C] in
lemma success_sum (S : Finset R) :
    hits L.ν L.good S =
      ∑ y : (j : J) → Y j, if (∑ j, L.project S j (y j)) = L.goal S
        then massAt L.P y else 0 := by
  let F (a : R → K) := if ∀ r ∈ S, a r = L.target r then (1 : ℝ) else 0
  have he : hits L.ν L.good S = ∑ x, L.ν x * F (L.obs x) := by
    unfold hits
    refine sum_congr rfl fun x _ => ?_
    simp only [good,F,mul_ite,mul_one,mul_zero]
    congr 1
  rw [he, L.push F]
  refine sum_congr rfl fun y _ => ?_
  have heq : (∀ r ∈ S, (L.h + ∑ j, L.f j (y j)) r = L.target r) ↔
      (∑ j, L.project S j (y j)) = L.goal S := by
    simp only [Pi.add_apply, funext_iff, Finset.sum_apply, goal, project, eq_sub_iff_add_eq,
      add_comm, Subtype.forall]
  simp only [F, heq, mul_ite, mul_one, mul_zero]

variable [Fintype K]

theorem joint_success (S : Finset R) (hp : ∀ r ∈ S, 0 < L.score r) :
    hits L.ν L.good S ≤ ∏ r ∈ S, (1 - L.score r) := by
  obtain ⟨g,hg,hi⟩ := match_subset L.matrix L.b L.s S hp
  rw [L.success_sum, ← prod_coe_sort]
  have ha := independent_atoms (K := K) L.P (L.project S) (fun e : S => L.slot (g e))
    (fun e => L.u (g e)) (fun e => L.v (g e)) (fun e => L.score e.val)
    L.p_nn L.p_total (fun e => (hp e.val e.property).le)
    (fun e => (hg e).trans (L.at_u _)) (fun e => (hg e).trans (L.at_v _)) hi (L.goal S)
  refine le_trans (le_of_eq ?_) ha
  refine sum_congr rfl fun y _ => ?_
  congr 1

end Comparison

end
end PhasePrices.RankTransport
