import DerivativeDecay.Exterior

/-!
# First crossings on a measured tree

Use variable radii on finite cylinder partitions of arbitrary depth.
Separation is required on the path space and never on its Euclidean image.
-/

namespace DerivativeDecay

noncomputable section

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Scale X}
  {p ρ a B u : ℝ} {k : ℕ}

structure Tree (μ : Measure X) (s : Scale X) (p ρ a B : ℝ) where
  cyl : X → ℕ → Set X
  rad : X → ℕ → ℝ
  prob : p ∈ Set.Ioc (0 : ℝ) 1
  shrink : ρ ∈ Set.Ioo (0 : ℝ) 1
  lower : a ∈ Set.Ioc (0 : ℝ) 1
  root : ∀ x, cyl x 0 = Set.univ
  start : ∀ x, rad x 0 = B
  nn : ∀ x n, 0 ≤ rad x n
  finite : ∀ n, (Set.range (fun x => cyl x n)).Finite
  measurable : ∀ x n, MeasurableSet (cyl x n)
  mem : ∀ x n, x ∈ cyl x n
  inside : ∀ x n, cyl x (n + 1) ⊆ cyl x n
  same : ∀ x n, ∀ y ∈ cyl x n, cyl y n = cyl x n ∧ rad y n = rad x n
  mass : ∀ x n, p * μ.real (cyl x n) ≤ μ.real (cyl x (n + 1))
  ratio : ∀ x n, rad x (n + 1) ∈ Set.Icc (a * rad x n) (ρ * rad x n)
  near : ∀ x n, ∀ y ∈ cyl x n, s.d x y ≤ rad x n
  far : ∀ x n, ∀ y ∉ cyl x n, rad x n ≤ s.d x y

namespace Tree

variable (R : Tree μ s p ρ a B)

theorem nested (x : X) {n l : ℕ} (h : n ≤ l) : R.cyl x l ⊆ R.cyl x n := by
  induction l, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ l _ ih => exact (R.inside x l).trans ih

theorem deeper (x : X) (n l : ℕ) :
    p ^ l * μ.real (R.cyl x n) ≤ μ.real (R.cyl x (n + l)) ∧
    R.rad x (n + l) ∈ Set.Icc (a ^ l * R.rad x n) (ρ ^ l * R.rad x n) := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [pow_succ', mul_assoc, ← Nat.add_assoc]
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left ih.1 R.prob.1.le).trans (R.mass _ _)
    · exact (mul_le_mul_of_nonneg_left ih.2.1 R.lower.1.le).trans (R.ratio _ _).1
    · exact (R.ratio _ _).2.trans (mul_le_mul_of_nonneg_left ih.2.2 R.shrink.1.le)

variable (cut : ρ ^ k * B ≤ u)

include cut in
theorem crosses (x : X) : ∃ n, R.rad x n ≤ u := by
  have h := (R.deeper x 0 k).2.2
  rw [Nat.zero_add, R.start] at h
  exact ⟨k, h.trans cut⟩

def depth (x : X) := Nat.find (R.crosses cut x)

theorem depth_le (x : X) : R.depth cut x ≤ k := by
  have h := (R.deeper x 0 k).2.2
  rw [Nat.zero_add, R.start] at h
  exact Nat.find_min' _ (h.trans cut)

theorem hit (x : X) : R.rad x (R.depth cut x) ≤ u :=
  Nat.find_spec (R.crosses cut x)

theorem previous (x : X) (n : ℕ) (hn : n < R.depth cut x) : u < R.rad x n :=
  lt_of_not_ge (Nat.find_min (R.crosses cut x) hn)

theorem hit_lower (hu : u ≤ B) (x : X) : a * u ≤ R.rad x (R.depth cut x) := by
  cases h : R.depth cut x with
  | zero =>
    have hu' := R.hit cut x
    rw [h] at hu'
    rw [R.start]
    exact (mul_le_of_le_one_left ((R.nn x 0).trans hu') R.lower.2).trans hu
  | succ n =>
    have hi := R.previous cut x n (by rw [h]; exact Nat.lt_succ_self _)
    exact (mul_le_mul_of_nonneg_left hi.le R.lower.1.le).trans (R.ratio _ _).1

def parent (x : X) := R.cyl x (R.depth cut x)

theorem depth_eq {x y : X} (h : y ∈ R.parent cut x) : R.depth cut y = R.depth cut x := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨?_, ?_⟩
  · rw [(R.same x _ y h).2]
    exact R.hit cut x
  · intro n hn
    rw [(R.same x _ y (R.nested x hn.le h)).2]
    exact (R.previous cut x n hn).not_ge

theorem parent_eq {x y : X} (h : y ∈ R.parent cut x) : R.parent cut y = R.parent cut x := by
  unfold parent
  rw [R.depth_eq cut h]
  exact (R.same x _ y h).1

theorem finite_parents : (Set.range (R.parent cut)).Finite := by
  have H : (⋃ n ∈ Finset.range (k + 1), Set.range (fun x => R.cyl x n)).Finite :=
    (Finset.range (k + 1)).finite_toSet.biUnion (fun i _ => R.finite i)
  refine H.subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨R.depth cut x, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (R.depth_le cut x)), x, rfl⟩

variable [IsProbabilityMeasure μ]

theorem parent_mass (x : X) : p ^ k ≤ μ.real (R.parent cut x) := by
  have h := (R.deeper x 0 (R.depth cut x)).1
  rw [R.root, probReal_univ, mul_one, Nat.zero_add] at h
  exact (pow_le_pow_of_le_one R.prob.1.le R.prob.2 (R.depth_le cut x)).trans h

def partition : Partition μ (Set.range (R.parent cut)) where
  cell i := i.val
  measurable i := by
    obtain ⟨Q, x, rfl⟩ := i
    exact R.measurable _ _
  pos i := by
    obtain ⟨Q, x, rfl⟩ := i
    exact (pow_pos R.prob.1 _).trans_le (R.parent_mass cut x)
  cover := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨⟨_, x, rfl⟩, R.mem x (R.depth cut x)⟩
  disjoint := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    apply Set.disjoint_left.mpr
    intro z hx hy
    exact h (Subtype.ext ((R.parent_eq cut hx).symm.trans (R.parent_eq cut hy)))

end Tree

end
end DerivativeDecay
