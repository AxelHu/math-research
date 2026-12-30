module

public import PriceWeyr.Columns

/-!
# A dyadic budget for lower bounds at every observation order

The k-th test uses a pair of equal degrees 3,4,8,16,... and puts mass
deg(k) · u(2^k - 1) on just one of its coordinates. The zeroth index
denotes the error at one copy. All summation estimates include that index.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Dyadic

/-- The smallest degree used is three, so that two distinct binary
irreducibles are available even for the first test. -/
def deg : ℕ → ℕ
  | 0 => 3
  | k+1 => 2^(k+2)

theorem deg_ge (k : ℕ) : 2^(k+1) ≤ deg k := by
  cases k
  · decide
  · exact le_rfl

theorem deg_pos (k : ℕ) : 0 < deg k :=
  lt_of_lt_of_le (by positivity) (deg_ge k)

theorem deg_mono : StrictMono deg := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k
  · decide
  · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

def mass (u : ℕ → ℝ) (k : ℕ) : ℝ := (deg k : ℝ) * u (2^k-1)

variable {u : ℕ → ℝ}

theorem mass_nonneg (hu : ∀ h, 0 ≤ u h) (k : ℕ) : 0 ≤ mass u k :=
  mul_nonneg (Nat.cast_nonneg _) (hu _)

private theorem block (hm : Antitone u) (k : ℕ) :
    mass u (k+1) ≤ 4 * ∑ j ∈ Finset.range (2^k), u (2^k+j) := by
  have hsum : ∑ _j ∈ Finset.range (2^k), u (2^(k+1)-1) ≤
      ∑ j ∈ Finset.range (2^k), u (2^k+j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply hm
    rw [pow_succ]
    omega
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 by norm_num))
  rw [mass, deg, pow_add, Nat.cast_mul]
  norm_num
  exact le_of_eq (by ring)

theorem partial_sum (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), mass u k ≤ 4 * ∑ h ∈ Finset.range (2^n), u h := by
  induction n with
  | zero =>
    norm_num [mass, deg]
    linarith [hu 0]
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, Nat.mul_two, Finset.sum_range_add u, mul_add]
    exact add_le_add ih (block hm n)

/-- Condensation with a quantitative bound, using preceding disjoint
dyadic blocks and handling the initial term separately. -/
theorem budget (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) (hs : Summable u) :
    Summable (mass u) ∧ ∑' k, mass u k ≤ 4 * ∑' h, u h := by
  have bound (s : Finset ℕ) : ∑ k ∈ s, mass u k ≤ 4 * ∑' h, u h := by
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
    have hsub : s ⊆ Finset.range (n+1) :=
      hn.trans (Finset.range_mono (Nat.le_succ _))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => mass_nonneg hu k)).trans ((partial_sum hu hm n).trans ?_)
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => hu i)) (by norm_num)
  exact ⟨summable_of_sum_le (mass_nonneg hu) bound,
    Real.tsum_le_of_sum_le (mass_nonneg hu) bound⟩

variable {ι : Type*} {i : ℕ → ι}

/-- Push the mass onto distinct coordinates. -/
def coeff (i : ℕ → ι) (u : ℕ → ℝ) := Function.extend i (mass u) 0

theorem coeff_apply (hi : Function.Injective i) (u : ℕ → ℝ) (k : ℕ) :
    coeff i u (i k) = mass u k := hi.extend_apply _ _ _

theorem coeff_zero {j : ι} (hj : j ∉ Set.range i) (u : ℕ → ℝ) : coeff i u j = 0 :=
  Function.extend_apply' _ (0 : ι → ℝ) j hj

theorem coeff_budget (hi : Function.Injective i)
    (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) (hs : Summable u) :
    Summable (fun j => |coeff i u j|) ∧ ∑' j, |coeff i u j| ≤ 4 * ∑' h, u h := by
  obtain ⟨hs', hb⟩ := budget hu hm hs
  have hz (j : ι) (hj : j ∉ Set.range i) : |coeff i u j| = 0 := by
    rw [coeff_zero hj, abs_zero]
  have happ (k : ℕ) : |coeff i u (i k)| = mass u k := by
    rw [coeff_apply hi, abs_of_nonneg (mass_nonneg hu k)]
  constructor
  · apply (hi.summable_iff (f := fun j => |coeff i u j|) hz).mp
    simpa only [Function.comp_def, happ] using hs'
  · have hsup : Function.support (fun j => |coeff i u j|) ⊆ Set.range i :=
      fun j hj => by_contra fun h => hj (hz j h)
    rw [← hi.tsum_eq hsup]
    simpa only [happ] using hb

end PhasePrices.Weyr.Dyadic
