module
public import PriceMixed.Cover

@[expose] public section

/-!
# Arbitrary off-diagonal rectangles for quadratic outputs

Split the actual input average by a partition of the slots. This gives
the block expression with no cost. A rectangle on disjoint column and
row sets is a submatrix of the resulting cross block.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Matrix
open scoped BigOperators ComplexConjugate

variable {K W I L : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem Character.conjugate {χ : K → ℂ} (hχ : Character χ) :
    Character (fun x => conj (χ x)) := by
  refine ⟨fun x => by rw [Complex.norm_conj, hχ.phase], fun x y => by simp [hχ.add], ?_⟩
  obtain ⟨c, hc⟩ := hχ.nontrivial
  exact ⟨c, fun he => hc (by simpa using congrArg conj he)⟩

theorem Character.zero {χ : K → ℂ} (hχ : Character χ) : χ 0 = 1 := by
  have hn : χ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hχ.phase]; exact one_ne_zero)
  exact mul_left_cancel₀ hn (by rw [← hχ.add, add_zero, mul_one])

theorem Character.sum {χ : K → ℂ} (hχ : Character χ) (s : Finset L) (f : L → K) :
    χ (∑ j ∈ s, f j) = ∏ j ∈ s, χ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hχ.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, hχ.add, ih]

section Partition

variable [Fintype I] [Fintype L] (A : Matrix L I K) (S : I → Prop) [DecidablePred S]

/-- Columns in one part of the partition. -/
def part : Matrix L (Subtype S) K := A.submatrix id Subtype.val

omit [Fintype L] in
theorem act_split (x : I → W) (j : L) :
    act A x j = act (part A S) (fun i => x i.val) j +
      act (part A (fun i => ¬ S i)) (fun i => x i.val) j := by
  exact (Fintype.sum_subtype_add_sum_subtype S (fun i => A j i • x i)).symm

omit [AddCommGroup W] in
theorem pack_split (f : I → W → ℂ) (x : I → W) :
    pack f x = pack (fun i : Subtype S => f i.val) (fun i => x i.val) *
      pack (fun i : {i // ¬S i} => f i.val) (fun i => x i.val) :=
  (Fintype.prod_subtype_mul_prod_subtype S (fun i => f i (x i))).symm

/-- The exact change of variables for testing quadratic outputs.
Input functions can be arbitrary complex functions here. -/
theorem mixed_split [DecidableEq I] [Fintype W]
    {χ : K → ℂ} (hχ : Character χ) (ha : Function.Bijective A.mulVec)
    (Q : L → W → K) (d : L → W) (f : I → W → ℂ) :
    mixed (lifted ha) d f (fun j x => χ (Q j x)) =
      ‖𝔼 z, block (part A S) (part A (fun i => ¬ S i)) (fun x => conj (χ x))
          Q d (pack (fun i : Subtype S => f i.val))
          (pack (fun i : {i // ¬S i} => f i.val)) z‖ := by
  unfold mixed
  refine congrArg norm (Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd S (fun _ => W))
    _ _ fun x => ?_)
  rw [pack_split S, Equiv.piEquivPiSubtypeProd_apply, block, output, hχ.sum]
  change _ * conj (∏ j, χ (Q j (act A x j + d j))) = _
  simp_rw [act_split A S x]
  ring

end Partition

section Rank

variable [Fintype I] [Fintype L] [DecidableEq L]

/-- The tested scalar matrix before taking an off-diagonal rectangle. -/
def tested (A : Matrix L I K) (H : L → W →ₗ[K] (W →ₗ[K] K)) (r t : W) : Matrix I I K :=
  Aᵀ * (diagonal (fun j => H j r t) * A)

omit [Fintype I] in
theorem tested_rect (A : Matrix L I K) (H : L → W →ₗ[K] (W →ₗ[K] K))
    (r t : W) (S : I → Prop) [DecidablePred S] :
    (tested A H r t).submatrix (fun i : {i // ¬S i} => i.val)
        (fun j : Subtype S => j.val) =
      entries (part A S) (part A (fun i => ¬ S i)) H r t := by
  rw [tested, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id,
    entries, part, part, Matrix.transpose_submatrix]

variable [DecidableEq I] [Fintype W] [Fintype K]

theorem cut_charge {χ : K → ℂ} (hχ : Character χ)
    {A : Matrix L I K} (ha : Function.Bijective A.mulVec)
    {Q : L → W → K} {H : L → W →ₗ[K] (W →ₗ[K] K)} (h : ∀ j, Polar (Q j) (H j))
    (d : L → W) {f : I → W → ℂ} (hf : ∀ i, Disk (f i))
    {a : ℕ} {l : ℝ} (hm : Real.exp (-(2 ^ a * l)) ≤
      mixed (lifted ha) d f (fun j x => χ (Q j x)))
    (r t : W) (S : I → Prop) [DecidablePred S] :
    (((tested A H r t).submatrix (fun i : {i // ¬ S i} => i.val)
      (fun j : Subtype S => j.val)).rank : ℝ) * Real.log (Fintype.card K) ≤
      2 * 2 ^ a * l := by
  rw [mixed_split A S hχ ha Q d f] at hm
  have h₁ : Disk (pack (fun i : Subtype S => f i.val)) := pack_disk fun i => hf i.val
  have h₂ : Disk (pack (fun i : {i // ¬ S i} => f i.val)) := pack_disk fun i => hf i.val
  rw [tested_rect]
  exact entries_charge hχ.conjugate (part A S) (part A (fun i => ¬ S i)) h d
    h₁ h₂ hm r t

theorem rectangle_charge {χ : K → ℂ} (hχ : Character χ)
    {A : Matrix L I K} (ha : Function.Bijective A.mulVec)
    {Q : L → W → K} {H : L → W →ₗ[K] (W →ₗ[K] K)} (h : ∀ j, Polar (Q j) (H j))
    (d : L → W) {f : I → W → ℂ} (hf : ∀ i, Disk (f i))
    {a : ℕ} {l : ℝ} (hm : Real.exp (-(2 ^ a * l)) ≤
      mixed (lifted ha) d f (fun j x => χ (Q j x)))
    (r t : W) {R S : Finset I} (hd : Disjoint R S) :
    ((minor (tested A H r t) R S).rank : ℝ) * Real.log (Fintype.card K) ≤
      2 * 2 ^ a * l := by
  have hx := cut_charge hχ ha h d hf hm r t (· ∈ S)
  let e := fun i : R => (⟨i.val, disjoint_left.mp hd i.property⟩ : {i // i ∉ S})
  have hl : 0 ≤ Real.log (Fintype.card K) :=
    Real.log_nonneg (by exact_mod_cast Fintype.one_lt_card.le)
  refine (mul_le_mul_of_nonneg_right ?_ hl).trans hx
  rw [Nat.cast_le]
  let B := (tested A H r t).submatrix (fun i : {i // i ∉ S} => i.val)
    (fun j : S => j.val)
  exact Matrix.rank_submatrix_le B e (id : S → S)

end Rank
end
end PhasePrices.Mixed
