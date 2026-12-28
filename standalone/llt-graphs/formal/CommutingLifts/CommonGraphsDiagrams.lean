module
public import CommutingLifts.CommonGraphsProfile
public import CommutingLifts.CollisionsPoints
public import CommutingLifts.CollisionsRowTwo
public import CommutingLifts.CumulantsCospin

/-!
# Profiles of actual cospin LLT products on tuples of single boxes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

open Cumulants Cumulants.Alternant Cumulants.Restrictions Collisions
open scoped Classical

attribute [local instance] ChainWeight.partType

variable {n : ℕ}

/-- Columns of length one in tuple order. The ordering of vertices is by
adjusted content. Thus their map to the ordered tuple can be nonidentity. -/
structure Cells (n : ℕ) where
  name : Perm (Fin n)
  content : Fin n → ℤ
  sorted : ∀ u v, u < v ↔
    content (name u) < content (name v) ∨
    content (name u) = content (name v) ∧ name u < name v

namespace Cells

def points (D : Cells n) : Four.Points n n where
  col := D.name
  diag := id
  x := D.content
  row := fun _ => 0
  onto j := D.name.surjective j
  sorted _ _ h := h
  separate _ _ h e := (h.ne e).elim
  ordered := by simpa using D.sorted

abbrev grid (D : Cells n) := D.points.grid

variable (D : Cells n)

def attacks : Attacks n := fun i j =>
  decide ((D.name i < D.name j ∧ D.content (D.name i) = D.content (D.name j)) ∨
    (D.name j < D.name i ∧ D.content (D.name j) = D.content (D.name i) + 1))

theorem forward {i j : Fin n} (h : D.attacks i j = true) : i < j := by
  rw [attacks,decide_eq_true_eq] at h
  rw [D.sorted]
  rcases h with h|h
  · exact Or.inr ⟨h.2,h.1⟩
  exact Or.inl (by omega)

theorem actual (i j : Fin n) :
    Four.directed D.grid i j ↔ D.attacks i j = true := by
  simp [attacks,Four.directed,grid,Four.Points.grid,Grid.ct,Grid.tag,points]

theorem minimum_zero (p : Fin n → Prop) :
    IsLeast {k | ∃ u : D.grid.Region p → ℕ, D.grid.legal u ∧ D.grid.inversions u = k} 0 := by
  have h := D.grid.min_block p
  simpa [Grid.offset,D.points.free.minimum] using h

end Cells

namespace Cells
variable (D : Cells (n+1))

abbrev tint : Fin (n+1) → Clr n := (finSuccEquiv n) ∘ D.name.symm
abbrev setting := Four.start D.grid D.tint

abbrev partition (c : Labels (n+1)) : Part n := Setoid.ker (c ∘ (finSuccEquiv n).symm)

/-- This polynomial uses the original block filling sums. -/
def blocks (c : Labels (n+1)) (m : ℕ) : MvPolynomial (Fin m) ℤ[X] :=
  ∏ j : Quotient (partition c), D.setting.llt (D.setting.inBlock (partition c) j) m

def observed (k : ℕ) (c : Labels (n+1)) : ℤ[X] :=
  schurCoeff ![n+1-k,k] (D.blocks c 2)

theorem labels (i : Fin (n+1)) :
    D.tint (D.grid.tag i) = finSuccEquiv n i := by
  change finSuccEquiv n (D.name.symm (D.name i)) = _
  rw [Equiv.symm_apply_apply]

theorem accumulated (c : Labels (n+1)) (w : Binary (n+1)) :
    D.setting.total (partition c) w = inv D.attacks c w := by
  rw [setting,Four.total_edges,Four.retained,Four.darts,filter_filter,sum_filter,
    Fintype.sum_prod_type,inv,internal]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [D.actual,D.labels,D.labels]
  have h : partition c (finSuccEquiv n i) (finSuccEquiv n j) ↔ c i = c j := by
    change c ((finSuccEquiv n).symm _) = c ((finSuccEquiv n).symm _) ↔ _
    simp
  rw [h]
  by_cases a : D.attacks i j = true
  · simp [a,D.forward a]
  simp [a]

theorem second (w : Binary (n+1)) : freq w 1 = ones w := by
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [h]; rfl
  rename_i h
  exact (show ∀ a : Fin 2, a ≠ 1 → 0 = a.val by decide) _ h

theorem collect (c : Labels (n+1)) (z : Fin 2 → ℕ) (hz : z 0 + z 1 = n+1) :
    (D.blocks c 2).coeff (expVec z) = slice D.attacks c (z 1) := by
  rw [blocks,Grid.Setting.products,Alternant.enumerate,MvPolynomial.coeff_sum,slice]
  refine sum_congr (univ_eq _ _) fun w _ => ?_
  rw [MvPolynomial.coeff_monomial,Grid.Setting.value,ite_eq_left (D.points.free.valid w),
      D.accumulated]
  have he : expVec z = expVec (freq w) ↔ ones w = z 1 := by
    rw [← second]
    constructor
    · exact fun h => (congrFun (Finsupp.equivFunOnFinite.symm.injective h) 1).symm
    intro h
    have hm := Alternant.mass w
    rw [Fin.sum_univ_two,Fintype.card_fin] at hm
    exact congrArg expVec (funext (Fin.forall_fin_two.mpr ⟨by omega,h.symm⟩))
  simp only [he]

theorem observed_eq (k : ℕ) (hk : k ≤ n+1) : D.observed k = profile D.attacks k := by
  funext c
  rw [observed,Rows.Pair.two_coeff,D.collect c _ (by simp;omega),profile]
  by_cases hk0 : k = 0
  · simp [hk0]
  rw [ite_eq_right (show (![n+1-k,k] : Fin 2 → ℕ) 1 ≠ 0 from hk0),
    ite_eq_right hk0,D.collect c _ (by simp;omega)]
  rfl

end Cells

def coincident (n : ℕ) : Cells n where
  name := Equiv.refl _
  content _ := 0
  sorted := by simp

theorem all_attacks (c : Labels n) (w : Binary n) :
    inv (coincident n).attacks c w = inv (complete n) c w := by
  unfold inv internal
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j ∧ c i = c j
  · simp [complete,Cells.attacks,coincident,h.1]
  simp only [ite_eq_right h]

theorem full_profile (k : ℕ) (h : k ≤ n+1) :
    (coincident (n+1)).observed k = profile (complete (n+1)) k := by
  rw [Cells.observed_eq _ k h]
  funext c
  simp only [profile,slice,all_attacks]

end CommonGraphs

end
end CommutingLifts
