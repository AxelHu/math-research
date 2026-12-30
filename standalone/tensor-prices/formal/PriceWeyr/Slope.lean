module

public import PriceWeyr.Coordinates

/-!
# A summable correction to the dimension price

Fresh coordinates of sufficiently large total weight can absorb the
dimension of a finite test at no extra cost in the sup norm. Tests with
signs then give an ℓ¹ bound on that finite set. Intersect the compact
sets of admissible slopes to
obtain one slope for all finite sets, without any countability assumption.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

variable {ι : Type*} {d : ι → ℕ} {p : ι → ℝ} {C : ℝ}

def Unbounded (d : ι → ℕ) : Prop := ∀ r : ℝ, ∃ i, r < (d i : ℝ)

/-- Infinite total degree suffices, even if all weights are equal. -/
def Abundant (d : ι → ℕ) : Prop :=
  ∀ r : ℝ, ∃ s : Finset ι, r < ∑ i ∈ s, (d i : ℝ)

theorem Unbounded.abundant (h : Unbounded d) : Abundant d := by
  intro r
  obtain ⟨i,hi⟩ := h r
  exact ⟨{i}, by simpa only [Finset.sum_singleton] using hi⟩

theorem abundant_of_positive [Infinite ι] (h : ∀ i, 0 < d i) : Abundant d := by
  intro r
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq ι n
  have hle : ∑ _i ∈ s, (1 : ℝ) ≤ ∑ i ∈ s, (d i : ℝ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast (show 1 ≤ d i from h i)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,hs] at hle
  exact ⟨s,hn.trans_le hle⟩

theorem Abundant.positive (h : Abundant d) : ∃ i, 0 < (d i : ℝ) := by
  obtain ⟨s,hs⟩ := h 0
  by_contra! hn
  exact hs.not_ge (Finset.sum_nonpos fun i _ => hn i)

theorem Abundant.fresh (h : Abundant d) (s : Finset ι) : ∃ t : Finset ι, Disjoint s t ∧
    ∑ i ∈ s, (d i : ℝ) < ∑ j ∈ t, (d j : ℝ) := by
  classical
  obtain ⟨u,hu⟩ := h (2 * ∑ i ∈ s, (d i : ℝ))
  refine ⟨(u ∪ s) \ s, Finset.disjoint_sdiff, ?_⟩
  have hu' : ∑ i ∈ u, (d i : ℝ) ≤ ∑ i ∈ u ∪ s, (d i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.cast_nonneg _)
  rw [← Finset.sum_sdiff (Finset.subset_union_right (s₁ := u) (s₂ := s))] at hu'
  linarith

private def direction (r : ℝ) : ℤ := if 0 ≤ r then 1 else -1

private theorem direction_abs (r : ℝ) : |(direction r : ℝ)| = 1 := by
  unfold direction
  split <;> simp

private theorem direction_mul (r : ℝ) : (direction r : ℝ) * r = |r| := by
  unfold direction
  split
  · rename_i hr
    simp [abs_of_nonneg hr]
  · rename_i hr
    simp [abs_of_neg (not_le.mp hr)]

/-- An integral signed test compares the entries on s with the slope
of the aggregate fresh coordinates in t. -/
theorem KernelBound.finite (h : KernelBound d p C) (s t : Finset ι) (dis : Disjoint s t)
    (ht : ∑ i ∈ s, (d i : ℝ) < ∑ j ∈ t, (d j : ℝ)) :
    ∑ i ∈ s, |p i - (∑ j ∈ t, p j) / (∑ j ∈ t, (d j : ℝ)) * (d i : ℝ)| ≤ C := by
  classical
  let D : ℕ := ∑ j ∈ t, d j
  have hD : (D : ℝ) = ∑ j ∈ t, (d j : ℝ) := Nat.cast_sum _ _
  rw [← hD] at ht ⊢
  have hpos : 0 < (D : ℝ) :=
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) ht
  let b := (∑ j ∈ t, p j) / (D : ℝ)
  let a (i : ι) := p i - b * (d i : ℝ)
  let v (i : ι) := direction (a i)
  let k : ℤ := ∑ i ∈ s, v i * (d i : ℤ)
  let z : ι →₀ ℤ :=
    (∑ i ∈ s, Finsupp.single i (v i * (D : ℤ))) - ∑ j ∈ t, Finsupp.single j k
  have hk : |(k : ℝ)| ≤ (D : ℝ) := by
    unfold k
    rw [Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht.le)
    apply Finset.sum_le_sum
    intro i _
    simp [abs_mul, v, direction_abs]
  have hz : pair (degree d) z = 0 := by
    unfold z
    rw [map_sub, map_sum, map_sum, sub_eq_zero]
    simp only [pair_single, degree, ← Finset.mul_sum, ← hD]
    unfold k
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    ring
  have hsize (i : ι) : |(z i : ℝ)| ≤ D := by
    unfold z
    rw [sub_apply, sum_apply, sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq]
    by_cases hi : i ∈ s
    · simp [hi, Finset.disjoint_left.mp dis hi, v, abs_mul, direction_abs]
    · by_cases ht' : i ∈ t
      · simpa [hi, ht'] using hk
      · simp [hi, ht']
  have hcomp : pair p z = (D : ℝ) * ∑ i ∈ s, |a i| := by
    have hat : ∑ j ∈ t, a j = 0 := by
      unfold a
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hD, sub_eq_zero]
      exact (div_mul_cancel₀ _ hpos.ne').symm
    have hp (i : ι) : p i = b * degree d i + a i := by
      unfold a degree
      ring
    rw [pair_split p a (degree d) b hp, hz, mul_zero, zero_add]
    unfold z
    rw [map_sub, map_sum, map_sum]
    simp only [pair_single, ← Finset.mul_sum, hat, mul_zero, sub_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_natCast, mul_comm _ (D : ℝ), mul_assoc]
    exact congrArg ((D : ℝ) * ·) (direction_mul (a i))
  have hbound := (le_abs_self _).trans (h z hz (D : ℝ) hpos.le hsize)
  rw [hcomp, mul_comm C] at hbound
  exact le_of_mul_le_mul_left hbound hpos

theorem KernelBound.slope_of_abundant (h : KernelBound d p C) (hd : Abundant d) :
    ∃ b : ℝ, ∀ s : Finset ι, ∑ i ∈ s, |p i - b * (d i : ℝ)| ≤ C := by
  classical
  obtain ⟨j, hj⟩ := hd.positive
  let good (s : Finset ι) : Set ℝ :=
    {b | ∑ i ∈ insert j s, |p i - b * (d i : ℝ)| ≤ C}
  have mono : Antitone good := by
    intro s t hst b hb
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => |p i - b * (d i : ℝ)|)
      (Finset.insert_subset_insert j hst) (fun _ _ _ => abs_nonneg _)) hb
  have dir : Directed (fun x y => x ⊇ y) good := by
    exact fun s t => ⟨s ∪ t, mono Finset.subset_union_left, mono Finset.subset_union_right⟩
  have ne (s : Finset ι) : (good s).Nonempty := by
    obtain ⟨t, dis, ht⟩ := hd.fresh (insert j s)
    exact ⟨_, h.finite _ t dis ht⟩
  have closed (s : Finset ι) : IsClosed (good s) := by
    apply isClosed_le _ continuous_const
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.sub (continuous_id.mul continuous_const)).abs
  have compact (s : Finset ι) : IsCompact (good s) := by
    refine (isCompact_Icc (a := (p j - C) / (d j : ℝ))
      (b := (p j + C) / (d j : ℝ))).of_isClosed_subset (closed s) ?_
    intro b hb
    have hjb : |p j - b * (d j : ℝ)| ≤ C :=
      (Finset.single_le_sum (f := fun i => |p i - b * (d i : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_insert_self j s)).trans hb
    rw [abs_le] at hjb
    constructor
    · exact (div_le_iff₀ hj).mpr (by linarith)
    · exact (le_div_iff₀ hj).mpr (by linarith)
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    good dir ne compact closed
  refine ⟨b, fun s => ?_⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_insert j s) (fun _ _ _ => abs_nonneg _)) (Set.mem_iInter.mp hb s)

theorem KernelBound.slope (h : KernelBound d p C) (hd : Unbounded d) :
    ∃ b : ℝ, ∀ s : Finset ι, ∑ i ∈ s, |p i - b * (d i : ℝ)| ≤ C :=
  h.slope_of_abundant hd.abundant

end PhasePrices.Weyr
