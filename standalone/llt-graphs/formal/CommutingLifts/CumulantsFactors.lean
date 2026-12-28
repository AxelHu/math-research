module
public import CommutingLifts.CumulantsRowMatrix

/-!
# Pairwise inversion counts and the effect of merging parameters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace PairTable

open RowMatrix Restrictions Coordinate

variable {S K I J : Type*} [CommRing S] [CommRing K] {s : ℕ}
  [IsDomain S] [DecompositionMonoid S] [Fintype J] [LinearOrder I] [Fintype I]

/-- A label j stands for an unordered pair of diagrams with a chosen
orientation. The two diagrams may have the same color. -/
structure Data (S : Type*) [CommRing S] (s : ℕ) (I J : Type*)
    [LinearOrder I] [Fintype I] [Fintype J] where
  left : J → Clr s
  right : J → Clr s
  z : J → S
  ne : ∀ e, z e ≠ 0
  separated : ∀ e f, e ≠ f → IsRelPrime (z e) (z f)
  shift : J → ℕ
  inv : I → J → ℕ
  small : ∀ i e, shift e ≤ inv i e

namespace Data

variable (D : Data S s I J)

open scoped Classical in
def kept (b : Part s) (e : J) (m : ℕ) : ℕ :=
  if b (D.left e) (D.right e) then m else 0

open scoped Classical in
def lost (b a : Part s) (e : J) (m : ℕ) : ℕ :=
  if Split b a (D.left e) (D.right e) then m else 0

def total (b : Part s) (v : J → ℕ) : S :=
  ∏ e, D.z e ^ D.kept b e (v e)

def diff (b a : Part s) (v : J → ℕ) : S :=
  ∏ e, D.z e ^ D.lost b a e (v e)

def extra (i : I) (e : J) := D.inv i e - D.shift e

omit [IsDomain S] [DecompositionMonoid S] in
theorem telescope (b a c : Part s) (h : a ≤ b) (g : c ≤ a) (v : J → ℕ) :
    D.diff b c v = D.diff b a v * D.diff a c v := by
  classical
  unfold diff
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [← pow_add]
  congr 1
  have hab : a (D.left e) (D.right e) → b (D.left e) (D.right e) := fun h' => h h'
  have hca : c (D.left e) (D.right e) → a (D.left e) (D.right e) := fun g' => g g'
  by_cases ha : a (D.left e) (D.right e)
  · simp [lost, Split, ha, hab ha]
  · have hc : ¬ c (D.left e) (D.right e) := fun x => ha (hca x)
    simp [lost, Split, ha, hc]

omit [IsDomain S] [DecompositionMonoid S] in
theorem ratio (b a : Part s) (h : a ≤ b) (i : I) :
    D.total b (D.inv i) =
      D.diff b a D.shift * (D.total a (D.inv i) * D.diff b a (D.extra i)) := by
  classical
  unfold total diff
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [← pow_add, ← pow_add]
  congr 1
  by_cases hb : b (D.left e) (D.right e)
  · by_cases ha : a (D.left e) (D.right e)
    · simp [kept, lost, Split, hb, ha]
    · simp [kept, lost, Split, hb, ha, extra, Nat.add_sub_of_le (D.small i e)]
  · have ha : ¬ a (D.left e) (D.right e) := fun h' => hb (h h')
    simp [kept, lost, Split, hb, ha]


omit [DecompositionMonoid S] in
theorem total_ne (b : Part s) (v : J → ℕ) :
    D.total b v ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun e _ => pow_ne_zero _ (D.ne e))

omit [DecompositionMonoid S] in
theorem diff_ne (b a : Part s) (v : J → ℕ) :
    D.diff b a v ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun e _ => pow_ne_zero _ (D.ne e))

omit [IsDomain S] [DecompositionMonoid S] in
theorem split_dvd (b a : Part s) (v : J → ℕ) : D.diff b a v ∣ D.total b v := by
  classical
  apply Finset.prod_dvd_prod_of_dvd
  intro e _
  apply pow_dvd_pow
  by_cases h : b (D.left e) (D.right e)
  · simp [lost, kept, Split, h]
    split <;> simp
  · simp [lost, kept, Split, h]

omit [IsDomain S] in
theorem coprime (b a : Part s) (v w : J → ℕ) :
    IsRelPrime (D.diff b a v) (D.total a w) := by
  classical
  apply IsRelPrime.prod_left
  intro e _
  apply IsRelPrime.prod_right
  intro g _
  by_cases h : e = g
  · subst g
    by_cases ha : a (D.left e) (D.right e)
    · simp [lost, Split, ha, isRelPrime_one_left]
    · simp [kept, ha, isRelPrime_one_right]
  · exact (D.separated _ _ h).pow

variable (φ : S →+* Pol K s)
  (hz : ∀ e, φ (D.z e) = color (D.left e) - color (D.right e))

include hz in
omit [IsDomain S] [DecompositionMonoid S] in
theorem graded_factors (b a : Part s) (v : J → ℕ) :
    Factored color (Split b a) (φ (D.diff b a v)) := by
  classical
  rw [diff, map_prod]
  apply Factored.prod
  intro e _
  rw [map_pow, hz]
  by_cases h : Split b a (D.left e) (D.right e)
  · generalize D.lost b a e (v e) = d
    induction d with
    | zero => rw [pow_zero]; exact Factored.one
    | succ d ih => rw [pow_succ]; exact ih.mul (Factored.edge h)
  · rw [lost, ite_eq_right h, pow_zero]
    exact Factored.one


/-- These are the four pieces of data from the unnormalized image:
triangularity, the good-row inversion formula (with basis signs chosen),
forgetting edges, and ambient divisibility. -/
structure Rows (D : Data S s I J) where
  L : Part s → Matrix I I S
  lower : ∀ b, (L b).IsLowerTriangular
  diag : ∀ b i, L b i i = D.total b (D.inv i)
  inc : ∀ b a, a ≤ b → ∃ U, L b = L a * U
  div : ∀ b i j, D.total b D.shift ∣ L b i j

namespace Rows

variable {D} (T : D.Rows)

def display : Display S s I where
  L := T.L
  P b a := D.diff b a D.shift
  lower := T.lower
  nonzero b i := by rw [T.diag]; exact D.total_ne _ _
  inc := T.inc
  unit a := by
    classical
    simp [diff, lost, Split]
  nonvanish b a _ := D.diff_ne b a _
  cocycle b a c h g := D.telescope b a c h g _
  content b a _ i j := (D.split_dvd b a _).trans (T.div b i j)
  relprime b a _ := by
    rw [Matrix.det_of_isLowerTriangular _ (T.lower a)]
    apply IsRelPrime.prod_right
    intro i _
    rw [T.diag]
    exact D.coprime b a _ _

variable (q : S →+* Pol K s) (hd : ∀ e, q (D.z e) = color (D.left e) - color (D.right e))

include hd in
theorem ratios : T.display.Ratios q := by
  intro b a h i
  refine ⟨D.diff b a (D.extra i), ?_, D.graded_factors q hd _ _ _⟩
  change T.L b i i = D.diff b a D.shift * (T.L a i i * _)
  rw [T.diag, T.diag]
  exact D.ratio _ _ h i

def restrictions (hy : ∀ e, q (D.z e) = color (D.left e) - color (D.right e)) :
    System K s I := T.display.specialize q (T.ratios q hy)

variable [IsDomain K]

include hd in
theorem exact (i : ℕ) (hi : i ≠ s)
    (v : (T.restrictions q hd).diagram.Vec (i+1))
    (hv : (T.restrictions q hd).diagram.boundary (i+1) v = 0) :
    ∃ u, v = (T.restrictions q hd).diagram.boundary i u :=
  (T.restrictions q hd).outside_top i hi v hv

end Rows


end Data
end PairTable

end Cumulants

end
end CommutingLifts
