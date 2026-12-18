import TraceDirections.SharpExamples
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Selected algebraic and finite combinatorial steps for trace directions:
rank of paired features, diagonal forms, the web of linear forms,
mixed coefficients, matched endpoints, and packing by transformed abscissae.
-/

namespace TraceDirections

open Matrix
open scoped BigOperators

section Rank
variable {k ι κ τ : Type*} [Field k] [Fintype ι] [Fintype κ] [Fintype τ]

/-- Two lists with at least s * r independent features apiece
cannot have identically vanishing cross pairing on m * r coordinates
when s exceeds half of m, unless r = 0. -/
theorem no_features (A : Matrix ι κ k) (B : Matrix κ τ k)
    {s m r : ℕ} (h : A * B = 0)
    (ha : s*r ≤ A.rank) (hb : s*r ≤ B.rank)
    (hc : Fintype.card κ = m*r) (hs : m < 2*s) : r = 0 := by
  have t := rank_add_rank_le_card_of_mul_eq_zero h
  rw [hc] at t
  by_contra hr
  have lt := Nat.mul_lt_mul_of_pos_right hs (Nat.pos_of_ne_zero hr)
  rw [Nat.mul_assoc, two_mul] at lt
  omega

/-- Weighted orthogonality of two tangent matrices, as in the cone lemma. -/
theorem diagonal_bound (A : Matrix ι κ k) (B : Matrix τ κ k)
    (d : κ → k) (hd : ∀ j, d j ≠ 0)
    (ho : ∀ i l, ∑ j, A i j * d j * B l j = 0) :
    A.rank + B.rank ≤ Fintype.card κ := by
  classical
  have hD : IsUnit (diagonal d).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  have h : A * diagonal d * Bᵀ = 0 := by
    ext i l
    rw [mul_apply]
    simpa only [mul_diagonal, transpose_apply, zero_apply] using ho i l
  simpa only [rank_mul_eq_left_of_isUnit_det _ _ hD, rank_transpose] using
    rank_add_rank_le_card_of_mul_eq_zero h

/-- The squared linear forms are independent under the strict
half-rank hypothesis on every nonempty support. The polarization
identity is tested only at basis vectors and their pairwise sums. -/
theorem squares_independent (A : Matrix ι κ k)
    (h2 : (2 : k) ≠ 0)
    (hr : ∀ J : Finset κ, J.Nonempty →
      Fintype.card J < 2*(A.submatrix id (fun j : J => j.val)).rank)
    (c : κ → k)
    (h : ∀ i j, ∑ l, c l * ((A i l + A j l)^2 - (A i l)^2 - (A j l)^2) = 0) :
    ∀ l, c l = 0 := by
  classical
  let J : Finset κ := Finset.univ.filter fun l => c l ≠ 0
  let M : Matrix ι J k := A.submatrix id (fun j : J => j.val)
  have nz (l : J) : c l ≠ 0 := (Finset.mem_filter.mp l.property).2
  have hz (i j) : ∑ l : J, M i l * c l * M j l = 0 := by
    let f := fun l => A i l * c l * A j l
    have hu : (∑ l, f l) = ∑ l ∈ J, f l := by
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro l hl hJ
      have cl : c l = 0 := by
        by_contra cn
        exact hJ (Finset.mem_filter.mpr ⟨hl,cn⟩)
      simp [f, cl]
    change (∑ l : J, f l) = 0
    have eq := Finset.sum_subtype (p := fun l => l ∈ J) (F := inferInstance)
      J (fun _ => Iff.rfl) f
    rw [← eq, ← hu]
    apply (mul_eq_zero.mp (show 2 * (∑ l, f l) = 0 from ?_)).resolve_left h2
    rw [← h i j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [f]
    ring
  have bd := diagonal_bound M M (fun l => c l) nz hz
  intro l
  by_contra cn
  have nj : J.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,cn⟩⟩
  have bad : Fintype.card J < 2*M.rank := hr J nj
  omega

end Rank


section Pairs
variable {E : Type*} [Field E] {a : E}

/-- Vanishing of the first two mixed coefficients, after removing
the binomial factors. Here j = t+3, and e is the sign. -/
theorem leading_unit (t : ℕ) (e : E) (h2 : (2 : E) ≠ 0) (ha : a ≠ 0)
    (h1 : (a+1)^t * (a+1)^2 * (a-1) + e*(a-1)^t * (a-1)^2 * (a+1) = 0)
    (h2' : (a+1)^t * (a+1) * (a-1)^2 + e*(a-1)^t * (a-1) * (a+1)^2 = 0) :
    a = 1 ∨ a = -1 := by
  by_contra! bad
  have hu : a+1 ≠ 0 := by
    intro h
    apply bad.2
    linear_combination h
  have hv : a-1 ≠ 0 := sub_ne_zero.mpr bad.1
  have hz : (2:E)^2 * a * (a+1)^t * (a+1) * (a-1) = 0 := by
    linear_combination (a+1)*h1 - (a-1)*h2'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ h2) ha) (pow_ne_zero t hu)) hu) hv hz

theorem leading_two (h2 : (2 : E) ≠ 0) (h : (2:E)^2 * (a+1) * (a-1) = 0) :
    a = 1 ∨ a = -1 := by
  rcases mul_eq_zero.mp h with e | e
  · right
    have ha := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ h2)
    linear_combination ha
  · exact Or.inl (sub_eq_zero.mp e)

/-- Matched parabola endpoints and the separable phases of degree ≤ 2. -/
theorem endpoints (x y u v z ξ η : E) (h2 : (2 : E) ≠ 0)
    (hz : z * (x-u) = y-v) (hξ : 2*ξ = z+(x-u)) (hη : 2*η = z-(x-u)) :
    ξ-η = x-u ∧ ξ^2-η^2 = y-v ∧
      ∀ b c : E, (b*ξ+c*ξ^2)-(b*η+c*η^2) = (b*x+c*y)-(b*u+c*v) := by
  have hd : ξ-η = x-u := by
    apply mul_left_cancel₀ h2
    linear_combination hξ - hη
  have hs : ξ+η = z := by
    apply mul_left_cancel₀ h2
    linear_combination hξ + hη
  have hq : ξ^2-η^2 = y-v := by rw [sq_sub_sq,hs,hd,hz]
  refine ⟨hd,hq,?_⟩
  intro b c
  linear_combination b*hd + c*hq

/-- Parametrizing the two admissible orientations by the derivative centre. -/
theorem reparametrize (b d x y u v : E) (ha : a^2 = 1)
    (hu : u = a*x + b) (hv : v = a*y + b) :
    (x-y, (a*x^2+2*b*x+d)-(a*y^2+2*b*y+d)) = (a*(u-v),a*(u^2-v^2)) := by
  rw [hu,hv]
  apply Prod.ext
  · dsimp
    linear_combination (y-x)*ha
  · dsimp
    linear_combination (a*(y^2-x^2)+2*b*(y-x))*ha

end Pairs


section Packing
open Finset

/-- The incidence bound used after the change of parameters.
A family of subsets of K is represented by 0-1 indicators. -/
theorem packing {I K : Type*} [Fintype I] [Fintype K]
    (b : I → K → ℕ) (hb : ∀ i x, b i x * b i x = b i x)
    (hp : ∀ i j, i ≠ j → (∑ x, b i x * b j x) ≤ 1) :
    (∑ i, ∑ x, b i x)^2 ≤
      Fintype.card K * ((∑ i, ∑ x, b i x) + Fintype.card I ^ 2) := by
  classical
  have pair (i j : I) : (∑ x, b i x * b j x) ≤
      (if i = j then ∑ x, b i x else 0) + 1 := by
    by_cases h : i = j
    · subst j
      simp [hb]
    · simpa [h] using hp i j h
  have double : (∑ x, (∑ i, b i x)^2) ≤ (∑ i, ∑ x, b i x) + Fintype.card I ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ∑ x, b i x * b j x := by
        simp only [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp [Nat.mul_comm]
      _ ≤ ∑ i, ∑ j, ((if i = j then ∑ x, b i x else 0) + 1) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
      _ = _ := by simp [sum_add_distrib, pow_two]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℕ)) (fun x => ∑ i, b i x)
  simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at cs
  rw [sum_comm] at cs
  exact cs.trans (Nat.mul_le_mul_left _ double)

/-- General cost of repeated projection values when nonzero
in-fibre differences use at most R available labels. -/
theorem vertical {K : Type*} [Fintype K] (b : K → ℕ) {R : ℕ}
    (h : (∑ x, b x * (b x - 1)) ≤ R) :
    (∑ x, b x)^2 ≤ Fintype.card K * ((∑ x, b x) + R) := by
  have identity (x) : b x ^ 2 = b x + b x * (b x - 1) := by
    cases b x with
    | zero => simp
    | succ n => simp only [Nat.add_one_sub_one]; ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℕ)) b
  simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one,
    identity,sum_add_distrib] at cs
  exact cs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))

end Packing

section SignedLayers

open scoped BigOperators
open SharpExamples

variable {E I : Type*} [Field E] [Fintype E] [Fintype I]

/-- The nonzero directed difference set of a set of points. -/
def nonzeroDifferences (A : Set (E × E)) : Set (E × E) :=
  {d | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x-y = d}

/-- A translated copy of the parabola, with an optional minus sign. -/
def signedLayer (b : E × E) (reversed : Bool) (U : Set E) : Set (E × E) :=
  (fun x => b + if reversed then -point x else point x) '' U

omit [Fintype E] in
theorem point_diff_mem_signed (b : E × E) (rev : Bool) (U : Set E) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) :
    point x - point y ∈ nonzeroDifferences (signedLayer b rev U) := by
  have hn : point x ≠ point y := fun h => hne (point_inj h)
  cases rev
  · refine ⟨b + point x, ⟨x, hx, rfl⟩, b + point y, ⟨y, hy, rfl⟩,
      fun e => hn (add_left_cancel e), ?_⟩
    abel
  · refine ⟨b + -point y, ⟨y, hy, rfl⟩, b + -point x, ⟨x, hx, rfl⟩, ?_, ?_⟩
    · intro e
      exact hn (neg_injective (add_left_cancel e).symm)
    · abel

/-- Disjoint nonzero differences for the actual signed, translated
parabola graphs force the packing inequality in the reverse proof. -/
theorem signed_layer_packing (b : I → E × E) (s : I → Bool)
    (U : I → Finset E)
    (hd : Pairwise (fun i j =>
      Disjoint (nonzeroDifferences (signedLayer (b i) (s i) ↑(U i)))
        (nonzeroDifferences (signedLayer (b j) (s j) ↑(U j))))) :
    (∑ i, (U i).card)^2 ≤
      Fintype.card E * ((∑ i, (U i).card) + Fintype.card I ^ 2) := by
  classical
  have hi (i j : I) (hne : i ≠ j) : ((U i) ∩ (U j)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    by_contra e
    exact Set.disjoint_left.mp (hd hne)
       (point_diff_mem_signed (b i) (s i) _ (Finset.mem_inter.mp hx).1
         (Finset.mem_inter.mp hy).1 e)
       (point_diff_mem_signed (b j) (s j) _ (Finset.mem_inter.mp hx).2
         (Finset.mem_inter.mp hy).2 e)
  let ind : I → E → ℕ := fun i x => if x ∈ U i then 1 else 0
  have sq (i : I) (x : E) : ind i x * ind i x = ind i x := by
    by_cases x ∈ U i <;> simp [ind, *]
  have inter (i j : I) : (∑ x, ind i x * ind j x) = ((U i) ∩ (U j)).card := by
    calc
      _ = ∑ x : E, if x ∈ (U i) ∩ (U j) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h₁ : x ∈ U i <;> by_cases h₂ : x ∈ U j <;> simp [ind,h₁,h₂]
      _ = _ := by
        rw [Finset.sum_boole]
        have he : (Finset.univ.filter fun x => x ∈ (U i) ∩ (U j)) = (U i) ∩ (U j) := by
          ext x
          simp
        exact congrArg Finset.card he
  have sum_ind (i : I) : (∑ x, ind i x) = (U i).card := by simp [ind]
  simpa only [sum_ind] using packing ind sq (fun i j h => (inter i j).trans_le (hi i j h))

end SignedLayers

end TraceDirections
