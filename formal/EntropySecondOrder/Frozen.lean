import EntropySecondOrder.PosteriorTest
import EntropySecondOrder.Secant

/-!
# A frozen second noise identifies every transported posterior test

There is no change of the label law when freezing the second coordinate.
All products on the two-noise space are integrable by the L² bounds.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)
open EntropyIncrements.Gauss.Correlated

theorem split_pair (B : Pair) (l : ℕ) {F G : Ω → H} {f g : Ω → ℝ → ℝ}
    (hf : ∀ i, ⇑(F i) =ᵐ[std] f i) (hg : ∀ i, ⇑(G i) =ᵐ[std] g i) :
    S.pair F (column B l G) =
      ∫ y : ℝ, (poly l).eval (-y) * ∑ i, S.w i *
        ∫ x, f i x * g i (B.ρ*x+B.τ*y) ∂std ∂std := by
  let M := fun z : ℝ × ℝ => B.ρ*z.1+B.τ*z.2
  let L := fun i => lift l (F i)
  let R := fun i => scatter B (G i)
  let J := fun i (z : ℝ × ℝ) => L i z * R i z
  have hJ (i : Ω) : Integrable (J i) (std.prod std) :=
    (Lp.memLp (L i)).integrable_mul (Lp.memLp (R i))
  have h₁ : MeasurePreserving Prod.fst (std.prod std) std := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (std.prod std) std := measurePreserving_snd
  have hm : MeasurePreserving M (std.prod std) std := mix_std _ _ B.unit
  have hj (i : Ω) : J i =ᵐ[std.prod std] fun z =>
      (poly l).eval (-z.2) * (f i z.1 * g i (M z)) := by
    have hL : ⇑(L i) =ᵐ[std.prod std] fun z => F i z.1 * mode l z.2 :=
      tensor_ae _ _
    have hR : ⇑(R i) =ᵐ[std.prod std] g i ∘ M :=
      (Lp.coeFn_compMeasurePreserving _ hm).trans
        (hm.quasiMeasurePreserving.ae_eq_comp (hg i))
    filter_upwards [hL,hR,h₁.quasiMeasurePreserving.ae_eq_comp (hf i),
      h₂.quasiMeasurePreserving.ae_eq_comp (mode_ae l)] with z hx hy ha hb
    simp only [Function.comp_apply] at hy ha hb
    unfold J
    rw [hx,hy,ha,hb]
    ring
  have he (i : Ω) : ⟪F i, column B l G i⟫ =
      ∫ y : ℝ, (poly l).eval (-y) * ∫ x, f i x * g i (B.ρ*x+B.τ*y) ∂std ∂std := by
    rw [column,part_test,L2.inner_def]
    have eq1 : (∫ z, ⟪lift l (F i) z,scatter B (G i) z⟫ ∂std.prod std) =
        ∫ z, J i z ∂std.prod std := by
      apply integral_congr_ae
      filter_upwards with z
      unfold J
      rw [mul_comm]
      rfl
    rw [eq1,integral_congr_ae (hj i),integral_prod_symm _ ((hJ i).congr (hj i))]
    simp only [M,integral_const_mul]
  have hi (i : Ω) : Integrable (fun y => (poly l).eval (-y) *
      ∫ x, f i x * g i (B.ρ*x+B.τ*y) ∂std) std := by
    simpa only [M,integral_const_mul] using ((hJ i).congr (hj i)).integral_prod_right
  simp only [pair,he]
  have hs := integral_finset_sum univ (fun i _ => (hi i).const_mul (S.w i))
  simp only [integral_const_mul] at hs
  rw [← hs]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem transfer (B : Pair) (t r : ℝ) (he : B.ρ * exp r = exp t) :
    (S.table t).Transfer (S.table r) B := by
  intro j l k
  rw [S.coeff_pair]
  change S.pair (S.modes r k) (column B l (S.modes t j)) =
    S.pair (fun _ => mode k) (column B l (S.modes t j))
  rw [S.split_pair B l (S.modes_ae r k) (S.modes_ae t j),
    S.split_pair B l (fun _ => mode_ae k) (S.modes_ae t j)]
  apply integral_congr_ae
  filter_upwards with y
  let φ := fun x => S.posterior (poly j) t (B.ρ*x + B.τ*y)
  have hφ (i : Ω) (x : ℝ) : φ (x + exp r * S.Z i) =
      S.observed (poly j) i t (B.ρ*x+B.τ*y) := by
    unfold φ observed
    rw [mul_add,← mul_assoc,he]
    congr 1
    ring
  have hi (i : Ω) : MemLp (fun x => φ (x + exp r * S.Z i)) 2 std := by
    simp_rw [hφ]
    have h := S.observed_regular (poly j) i
    exact h.bounded.affine t (h.cont t) B.ρ (B.τ*y)
  have H := S.test_identity (poly k) r φ hi
  simp_rw [hφ] at H
  rw [H]

theorem coherent : Coherent S.table := by
  intro t u hu
  apply S.transfer
  change exp (-u) * exp (t+u) = exp t
  rw [← Real.exp_add]
  congr 1
  ring

end Signal
end EntropySecondOrder
