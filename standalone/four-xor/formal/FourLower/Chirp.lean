module

public import FourLower.Symmetric

@[expose] public section

/-!
# Completing the square on the left image

Put H = im(F). The maps α : W → H and β : W → H satisfy
D(αx,βy) = F(x,y) for a perfect symmetric D on H. A single refinement
of D produces quadratic optimizers on both sides. No arbitrary choices
of row-by-row Fourier phases are needed.
-/

noncomputable section

namespace FourLower

open Finset FourGame FourAnalysis
open scoped BigOperators ComplexConjugate

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem mean_onto [Fintype G] [Fintype H] (α : G →+ H) (ha : Function.Surjective α)
    (f : H → ℂ) : (𝔼 x, f (α x)) = 𝔼 z, f z := by
  have he (z : H) : (𝔼 x, f (α x + z)) = 𝔼 x, f (α x) := by
    obtain ⟨u,rfl⟩ := ha z
    simp only [← map_add]
    exact mean_shift (fun x => f (α x)) u
  calc
    _ = 𝔼 z : H, 𝔼 x, f (α x + z) := by simp only [he,Fintype.expect_const]
    _ = 𝔼 x, 𝔼 z, f (z + α x) := by rw [expect_comm]; simp only [add_comm]
    _ = _ := by simp only [mean_shift, Fintype.expect_const]

theorem perfect_mean [Fintype H] (D : Pairing H) (hs : ∀ x y, D x y = D y x)
    (hi : Function.Injective D) {u : H → Angle} (hu : Refines D u) :
    ‖𝔼 z, phase (u z)‖ = Real.sqrt ((Nat.card H : ℝ)⁻¹) := by
  classical
  let f := phase ∘ u
  have he (a : H) : (𝔼 z, diff a f z) = if a = 0 then 1 else 0 := by
    by_cases ha : a = 0
    · subst a
      simp only [diff,add_zero,unit_mul_conj (phase_norm _),Fintype.expect_const,ite_true,f,
        Function.comp_apply]
    rw [ite_eq_right ha]
    have hn : D a ≠ 0 := by rw [← map_zero D, hi.ne_iff]; exact ha
    have hz : (𝔼 z, phase (D a z)) = 0 := by
      rw [Fintype.expect_eq_sum_div_card]
      exact (congrArg (fun c => c / (Fintype.card H : ℂ)) (sum_char_zero _ hn)).trans
        (zero_div _)
    simp only [f,refinement_diff hu,hs _ a,phase_sub,← mul_expect,← mean_conj,hz,map_zero,
      mul_zero]
  have hsq := shift_square (AddMonoidHom.id H) f
  have shift (x) : (𝔼 z, f (x + z)) = 𝔼 z, f z := by
    simp only [add_comm x]
    exact mean_shift f x
  simp only [AddMonoidHom.id_apply, shift, Fintype.expect_const, he] at hsq
  rw [Fintype.expect_eq_sum_div_card (fun i : H => if i = 0 then (1 : ℂ) else 0), sum_ite_eq', ite_eq_left (mem_univ _),
    Complex.div_natCast_re, Complex.one_re, one_div] at hsq
  rw [Nat.card_eq_fintype_card, ← hsq,Real.sqrt_sq (norm_nonneg _)]
  rfl

def evaluation (F : Pairing G) : G →+ F.range →+ Angle :=
  F.range.subtype.flip

theorem complete_square [Fintype G] (F : Pairing G) :
    ∃ r s : G → ℂ, Quadratic r ∧ Quadratic s ∧
      ‖𝔼 x, 𝔼 y, r x * (phase (-F x y) * s y)‖ =
        Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹) := by
  let α := F.rangeRestrict
  have ha : Function.Surjective α := F.rangeRestrict_surjective
  let : Finite F.range := Finite.of_surjective _ ha
  let := Fintype.ofFinite F.range
  obtain ⟨D,hs,hb⟩ := symmetric_duality F.range
  let e := AddEquiv.ofBijective D hb
  let β : G →+ F.range := e.symm.toAddMonoidHom.comp (evaluation F)
  have cross (x y : G) : D (α x) (β y) = F x y := by
    rw [hs]
    have hz : D (β y) = evaluation F y := e.apply_symm_apply _
    rw [hz]
    rfl
  obtain ⟨u,hu⟩ := exists_refinement D hs
  have hq := refinement_quadratic hu
  refine ⟨(phase ∘ u) ∘ α,(phase ∘ u) ∘ β,hq.comp α,hq.comp β,?_⟩
  have he (x y : G) :
      phase (u (α x)) * (phase (-F x y) * phase (u (β y))) = phase (u (α x + β y)) := by
    rw [← phase_add, ← phase_add, add_left_comm, hu, cross, add_comm (u _), neg_add_cancel_left]
  have hmean (y : G) : (𝔼 x, phase (u (α x + β y))) = 𝔼 z, phase (u z) := by
    rw [mean_onto α ha (fun t => phase (u (t + β y)))]
    exact mean_shift (fun z => phase (u z)) _
  simp only [Function.comp_apply, he]
  rw [expect_comm]
  simp only [hmean, Fintype.expect_const]
  exact perfect_mean D hs hb.1 hu

end FourLower
