import ConditionalPowers.CopyFourier
import ConditionalPowers.StoppedCellPhase

/-! Genuine Euclidean normalized sums of independent copies at
one conditioning block. At least half the copies may supply the
variance; the other copies only satisfy the bounded phase test. -/
noncomputable section
namespace ConditionalPowers.NormalizedCopies
open Finset Real GaussianPairs CopyFourier
open scoped RealInnerProductSpace
variable {V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype I] [Fintype J] [DecidableEq J]

def normalizedPosition (Z : J→I→V) (w : J→I) :=
  (Real.sqrt (Fintype.card J:ℝ))⁻¹ • ∑ j,Z j (w j)

omit [Fintype I] [DecidableEq J] in
theorem actual_copies_wave (Z : J→I→V) (w : J→I) (ξ : V) :
    wave ξ (normalizedPosition Z w) =
      charPhase (∑ j,(-2*π/(Real.sqrt (Fintype.card J:ℝ)))*⟪ξ,Z j (w j)⟫) := by
  simp only [wave,normalizedPosition,charPhase,real_inner_smul_right,inner_sum,
    ← Finset.mul_sum,div_eq_mul_inv,mul_assoc]

theorem actual_copies_gaussian (p : J→I→ℝ) (Z : J→I→V)
    (hp : ∀ j i,0≤p j i) (h1 : ∀ j,∑ i,p j i=1) (ξ : V)
    (hm : ∀ j,∑ i,p j i*⟪ξ,Z j i⟫=0)
    (hd : ∀ j i a, |(-2*π/(Real.sqrt (Fintype.card J:ℝ)))*(⟪ξ,Z j i⟫-⟪ξ,Z j a⟫)|≤π)
    (G : Finset J) (hJ : 0<(Fintype.card J:ℝ)) (hG : (Fintype.card J:ℝ)/2≤G.card)
    (v : ℝ) (hv : 0≤v) (hVar : ∀ j∈G,v≤∑ i,p j i*(⟪ξ,Z j i⟫)^2) :
    ‖∑ w : J→I, (∏ j,(p j (w j):ℂ))*wave ξ (normalizedPosition Z w)‖^2 ≤ exp (-8*v) := by
  let N := (Fintype.card J:ℝ)
  have hN : 0<N := hJ
  let t := -2*π/Real.sqrt N
  let x (j : J) (i : I) := t*⟪ξ,Z j i⟫
  have hmx (j : J) : ∑ i,p j i*x j i=0 := by
    calc
      _ = t*(∑ i,p j i*⟪ξ,Z j i⟫) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [x]; ring
      _ = _ := by rw [hm,mul_zero]
  have hdx (j : J) (i a : I) : |x j i-x j a|≤π := by
    dsimp only [x]
    rw [← mul_sub]
    exact hd j i a
  have ht : t^2 = (4*π^2)/N := by
    dsimp only [t]
    rw [div_pow,Real.sq_sqrt hN.le]
    ring
  have hvx (j : J) (hj : j∈G) : (4*π^2*v)/N≤∑ i,p j i*(x j i)^2 := by
    calc
      _ = t^2*v := by rw [ht,div_mul_eq_mul_div]
      _ ≤ t^2*∑ i,p j i*(⟪ξ,Z j i⟫)^2 := mul_le_mul_of_nonneg_left (hVar j hj) (sq_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [x]
        ring
  simp_rw [actual_copies_wave]
  have H := normalized_good_copies p x G hp h1 hmx hdx (4*π^2*v) (by positivity) hJ hG hvx
  refine H.trans_eq ?_
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

end ConditionalPowers.NormalizedCopies
