import ReflectedPins.Endpoint

/-! Finite reflection rows. The cost of changing endpoints is included in the raw error E. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


/-- X is measured from 1 through j, the incoming amounts from 0
through j-1. Spatial rank is p minus the available cap at that index.
The only extra comparisons involving distinct indices are the rows. -/
structure Rows (n : ℕ) (p q E : ℝ) where
  S : Finset ℕ
  x : ℕ → ℝ
  α : ℕ → ℝ
  cap : ℕ → ℝ
  start : ∀ u ∈ S, 1 ≤ u
  stop : ∀ u ∈ S, 2*u ≤ n
  size : 1 ≤ E
  qpos : 0 ≤ q
  qle : q ≤ p
  start_zero : x 0 = 0
  active_zero : ∀ u ∈ S, x u = 0
  spatial : ∀ i, 0 ≤ x i
  joint : ∀ i, x i ≤ α i
  ceiling : ∀ i, α i ≤ p
  nonneg : ∀ i, 0 ≤ cap i
  rank : ∀ i, x i + cap i ≤ p
  input : ∀ j ≤ n, q*j ≤ (∑ i ∈ range j, α i)+E
  variation : (∑ i ∈ range n, |α (i+1)-α i|) ≤ E
  row : ∀ u ∈ S, (∑ k ∈ range u, max (α k-cap (2*u-k)) 0) ≤ E

variable {n : ℕ} {p q E : ℝ}

/-- A small finite tool: partial injectivity plus nonnegative outputs. -/
theorem inject_sum {α β : Type*} {s : Finset α} {t : Finset β}
    (f : α → β) (g : β → ℝ)
    (hg : ∀ y ∈ t, 0 ≤ g y) (h : ∀ x ∈ s, f x ∈ t) (hi : Set.InjOn f s) :
    (∑ x ∈ s, g (f x)) ≤ ∑ y ∈ t, g y := by
  classical
  have hh : s.image f ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h x hx
  rw [←sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hh (fun y hy _ => hg y hy)

theorem reverse_cut {m k : ℕ} (x : ℕ → ℝ) (h : k ≤ m) :
    (∑ i ∈ range m, x (i+1)) =
      (∑ i ∈ range (m-k), x (i+1)) + ∑ j ∈ range k, x (m-j) := by
  have ht := sum_range_add (fun i => x (i+1)) (m-k) k
  rw [Nat.sub_add_cancel h] at ht
  rw [ht,←sum_range_reflect (fun j => x (m-k+j+1)) k]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show m-k+(k-1-j)+1 = m-j by omega]

namespace Rows

variable (R : Rows n p q E)

def A (j : ℕ) := ∑ i ∈ range j, R.α i
def X (j : ℕ) := ∑ i ∈ range j, R.x (i+1)
def M (j : ℕ) : ℝ := (R.S.filter (fun i => i < j)).card
def z (j : ℕ) := p*j-R.X (2*j)
def loss (C : ℝ) (j : ℕ) := C*R.M j-R.z j
def spare (i : ℕ) := R.α i-R.x i
def c (b i : ℕ) := R.cap (2*b-i)
def defect (b i : ℕ) := max (R.α i-R.c b i) 0
def credit (b i : ℕ) := max (R.c b i-R.α i) 0

include R in
theorem pos : 0 < E := zero_lt_one.trans_le R.size

theorem spare_nn (i : ℕ) : 0 ≤ R.spare i := sub_nonneg.mpr (R.joint i)

theorem count_le (j : ℕ) : R.M j ≤ j := by
  have hh : R.S.filter (fun i => i < j) ⊆ range j :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have he := card_le_card hh
  rw [card_range] at he
  exact Nat.cast_le.mpr he

theorem sum_zero_shift (j : ℕ) :
    R.X j = (∑ i ∈ range j, R.x i)+R.x j := by
  have hh := sum_range_succ' R.x j
  rw [R.start_zero,add_zero,sum_range_succ] at hh
  exact hh.symm

theorem support_limit {b : ℕ} (hb : b ∈ R.S) : b+1 ≤ n := by
  have h := R.start b hb
  have h' := R.stop b hb
  omega

end Rows

end ReflectedPins
