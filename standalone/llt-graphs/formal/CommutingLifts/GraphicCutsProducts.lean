module
public import CommutingLifts.GraphicCutsLinear

/-!
# A product of linear forms realizing the tree distances
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift

variable {V E : Type*} [DecidableEq E] {K : Type*} [CommRing K]

def charge (P : V → Finset E) (i j : V) (e : E) : ℕ :=
  (if e ∈ P i \ P j then 1 else 0) + (if e ∈ P j \ P i then 1 else 0)

def flag (K : Type*) [CommRing K] (P : V → Finset E) (e : E) (i : V) : K :=
  if e ∈ P i then 1 else 0

theorem charge_sum [Fintype V] {B : Square V} {P : V → Finset E} (h : Paths B P)
    (i j : V) : ∑ e ∈ active P, charge P i j e = distance B i j := by
  unfold charge
  rw [sum_add_distrib, sum_boole, sum_boole, filter_mem_eq_inter]
  have h₁ : P i \ P j ⊆ active P := sdiff_subset.trans (on_path P i)
  have h₂ : P j \ P i ⊆ active P := sdiff_subset.trans (on_path P j)
  rw [inter_eq_right.mpr h₁, filter_mem_eq_inter, inter_eq_right.mpr h₂]
  have ha := card_sdiff_add_card_inter (P i) (P j)
  have hb := card_sdiff_add_card_inter (P j) (P i)
  rw [h.joint, h.depth] at ha
  rw [inter_comm, h.joint, h.depth] at hb
  unfold distance
  simp only [Nat.cast_id]
  omega

theorem charge_bound (n : ℕ) (P : Labels n → Finset E) (i j : Labels n) (e : E) :
    deg (directions K n i - directions K n j) (linear n (flag K P e)) ≤ charge P i j e := by
  unfold deg
  rw [along]
  by_cases hc : flag K P e i = flag K P e j
  · simp [hc]
  · have hp : 1 ≤ charge P i j e := by
      by_cases hi : e ∈ P i <;> by_cases hj : e ∈ P j <;>
        simp [flag, charge, hi, hj] at hc ⊢
    apply le_trans _ hp
    apply (Polynomial.natDegree_add_le _ _).trans
    refine max_le (by simp) ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

theorem deg_prod (s : Finset E) {I : Type*} (v : I → K) (f : E → Forms I K) :
    deg v (∏ e ∈ s, f e) ≤ ∑ e ∈ s, deg v (f e) := by
  induction s using Finset.induction_on with
  | empty => simp [deg]
  | @insert e s he ih =>
    rw [prod_insert he, sum_insert he]
    unfold deg at *
    rw [map_mul]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left ih _)

local instance labels (n : ℕ) : Fintype (Labels n) := allLabels n

def product (K : Type*) [CommRing K] (n : ℕ) (P : Labels n → Finset E) : Form n K :=
  ∏ e ∈ active P, linear n (flag K P e)

theorem product_edges (K : Type*) [CommRing K] (n : ℕ)
    {B L : Square (Labels n)} {P : Labels n → Finset E}
    (h : Paths B P) (hl : Fits B L) : edges L (directions K n) (product K n P) := by
  intro i j
  apply (deg_prod _ _ _).trans
  apply le_trans _ (hl i j)
  rw [← charge_sum h]
  exact sum_le_sum fun e _ => charge_bound n P i j e

theorem product_step (K : Type*) [CommRing K] (n : ℕ)
    {B : Square (Labels (n+1))} {P : Labels (n+1) → Finset E}
    {a k : ℕ} (h : Paths B P) (g : Top B a k) :
    ∃ f, product K (n+1) P = MvPolynomial.X none ^ k * f ∧
        restrict K (Coordinates n) f = product K n (previous P) := by
  let s := active (previous P)
  have hs : s ⊆ active P := by
    intro e he
    obtain ⟨i,hi⟩ := active_mem.mp he
    exact active_mem.mpr ⟨some i,hi⟩
  refine ⟨∏ e ∈ s, linear (n+1) (flag K P e), ?_, ?_⟩
  · have hnew : ∏ e ∈ active P \ s, linear (n+1) (flag K P e) =
        MvPolynomial.X none ^ k := by
      have hs' : #(active P \ s) = k := singleton_count h g
      rw [← hs', ← prod_const]
      apply prod_congr rfl
      intro e he
      change e ∈ active P \ active (previous P) at he
      rw [erase_new] at he
      obtain ⟨h₀,h₁⟩ := mem_sdiff.mp he
      apply linear_vertex
      · simp [flag, h₀]
      · intro i
        have hn : e ∉ P (some i) := fun hi => h₁ (active_mem.mpr ⟨i,hi⟩)
        simp [flag, hn]
    rw [← hnew, prod_sdiff hs]
    rfl
  · rw [map_prod]
    apply prod_congr rfl
    intro e _
    exact linear_rest n _

end Shift

end GraphicCuts

end
end CommutingLifts
