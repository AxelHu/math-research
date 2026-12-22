import EntropySubgroups.Section.Bridge
import EntropySubgroups.Cover.Blocks

/-!
# Two laws with arbitrary zero masses

Restrict the two inputs separately to their positive supports. The product
is indexed by a Boolean pair of possibly different finite alphabets.
Testing against all functions identifies the sum and both singleton laws.
-/

noncomputable section

open Finset EntropyIncrements.Gauss
open EntropySubgroups.Section EntropySubgroups.Cover

namespace EntropySubgroups.Profile

universe u

variable {G : Type u} [Fintype G]

private def live (X : G → ℝ) : Finset G := univ.filter (fun x => 0 < X x)

private theorem restrict_test {X : G → ℝ} (hX : IsLaw X) :
    SameLaw (fun x : ↥(live X) => X x.val) X (fun x => x.val) id := by
  intro f
  rw [← sum_subtype (live X) (fun _ => Iff.rfl) (fun x => X x * f x)]
  rw [live, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < X i
  · rw [if_pos hi]; rfl
  · rw [if_neg hi, le_antisymm (le_of_not_gt hi) (hX.1 i), zero_mul]

private def pairEquiv (Ω : Bool → Type u) : (∀ b, Ω b) ≃ Ω true × Ω false where
  toFun a := (a true, a false)
  invFun p b := by cases b; exact p.2; exact p.1
  left_inv a := by funext b; cases b <;> rfl
  right_inv p := rfl

private theorem pair_test {Ω : Bool → Type u} [∀ b, Fintype (Ω b)]
    (w : ∀ b, Ω b → ℝ) (T : ∀ b, Ω b → G) (X Y : G → ℝ)
    (hx : SameLaw (w true) X (T true) id) (hy : SameLaw (w false) Y (T false) id)
    (F : G → G → ℝ) :
    (∑ a, weight w a * F (T true (a true)) (T false (a false))) =
      ∑ i, ∑ j, X i * Y j * F i j := by
  calc
    _ = ∑ a : Ω true × Ω false,
        w true a.1 * w false a.2 * F (T true a.1) (T false a.2) := by
      refine Fintype.sum_equiv (pairEquiv Ω) _ _ fun a => ?_
      rw [weight, Fintype.prod_bool]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← mul_sum]
      have hy' (i : G) := hy (F i)
      simp only [hy', id_eq]
      exact hx (fun i => ∑ j, Y j * F i j)

variable [AddCommGroup G]

/-- A positive two-coordinate model with exactly the three prescribed entropies. -/
theorem pair_labels {X Y : G → ℝ} (hX : IsLaw X) (hY : IsLaw Y) :
    ∃ (Ω : Bool → Type u) (_inst : ∀ b, Fintype (Ω b)) (w : ∀ b, Ω b → ℝ)
      (T : ∀ b, Ω b → G), (∀ b i, 0 < w b i) ∧ (∀ b, ∑ i, w b i = 1) ∧
      discreteEntropy (weight w) (Cover.Y T) = Hsum X Y ∧
      discreteEntropy (weight w) (Cover.Z T {true}) = H X ∧
      discreteEntropy (weight w) (Cover.Z T {false}) = H Y := by
  let P : Bool → G → ℝ := fun b => if b then X else Y
  have hP (b : Bool) : IsLaw (P b) := by cases b; exact hY; exact hX
  let Ω := fun b => ↥(live (P b))
  let w := fun (b : Bool) (i : Ω b) => P b i.val
  let T := fun (b : Bool) (i : Ω b) => i.val
  have hw (b : Bool) (i : Ω b) : 0 < w b i := (mem_filter.mp i.property).2
  have ht (b : Bool) : ∑ i, w b i = 1 := by
    have h := restrict_test (hP b) (fun _ => 1)
    simpa only [mul_one, (hP b).2] using h
  have hpair := pair_test w T X Y (restrict_test hX) (restrict_test hY)
  have hadd : SameLaw (weight w) (conv X Y) (Cover.Y T) id := by
    intro f
    simpa only [Cover.Y, Fintype.sum_bool, id_eq] using
      (hpair (fun x y => f (x+y))).trans (conv_test X Y f).symm
  have hleft : SameLaw (weight w) X (Cover.Z T {true}) id := by
    intro f
    simpa only [Cover.Z, sum_singleton, ← sum_mul, ← mul_sum, hY.2, mul_one, id_eq] using
      hpair (fun x _ => f x)
  have hright : SameLaw (weight w) Y (Cover.Z T {false}) id := by
    intro f
    simpa only [Cover.Z, sum_singleton, mul_assoc, ← mul_sum, ← sum_mul, hX.2, one_mul,
      id_eq] using hpair (fun _ y => f y)
  refine ⟨Ω, inferInstance, w, T, hw, ht, ?_, ?_, ?_⟩
  · rw [Hsum, H_eq_discreteEntropy, hadd.entropy]
  · rw [H_eq_discreteEntropy, hleft.entropy]
  · rw [H_eq_discreteEntropy, hright.entropy]

end EntropySubgroups.Profile
