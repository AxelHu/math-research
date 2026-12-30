module
public import SquareRepair.Pivot

/-!
# Geometric levels and a single weighted minor
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {K R C I J : Type*} [Field K] [DecidableEq I] [DecidableEq J]

def mass (L : List (ℝ × Pool R C)) := (L.map Prod.fst).sum

def energy (A : Matrix R C K) (L : List (ℝ × Pool R C)) :=
  (L.map (fun z => z.1 * ((z.2.mat A).rank : ℝ))).sum

def Separated (L : List (ℝ × Pool R C)) := L.Pairwise (fun x y => 4 * y.1 ≤ x.1)

lemma lower_levels (u : ℝ) (hu : 0 ≤ u) (L : List (ℝ × Pool R C))
    (h : Separated L) (hL : ∀ z ∈ L, 4 * z.1 ≤ u)
    (hn : ∀ z ∈ L, 0 ≤ z.1) : 3 * mass L ≤ u := by
  induction L generalizing u with
  | nil => simpa [mass] using hu
  | cons z L ih =>
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp h
    have hb := ih z.1 (hn _ (List.mem_cons_self ..)) hs ht
      (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    have hm : mass (z :: L) = z.1 + mass L := by simp [mass]
    rw [hm]
    linarith [hL _ (List.mem_cons_self ..)]

lemma step_charge [DecidableEq R] [DecidableEq C]
    (u : ℝ) (P : Pool R C) (S T : Finset (R × C)) (w : R × C → ℝ)
    (hw : ∀ x ∈ P.rows, ∀ y ∈ P.cols, u ≤ w (x,y))
    (hst : S ⊆ T) (ht : T ⊆ S ∪ P.rows ×ˢ P.cols) :
    ((T.card : ℝ) - S.card) * u ≤ (∑ e ∈ T, w e) - ∑ e ∈ S, w e := by
  rw [← sum_sdiff_eq_sub hst, ← Nat.cast_sub (card_le_card hst), ← card_sdiff_of_subset hst,
    ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  have hp := mem_product.mp ((mem_union.mp (ht (mem_sdiff.mp he).1)).resolve_left
    (mem_sdiff.mp he).2)
  exact hw e.1 hp.1 e.2 hp.2

lemma schedule_from (A : Matrix R C K) (ρ : R → I) (σ : C → J)
    (D : ℕ) (w : R × C → ℝ) (L : List (ℝ × Pool R C))
    (h : Separated L) (hn : ∀ z ∈ L, 0 ≤ z.1)
    (ht : ∀ z ∈ L, z.2.thin ρ σ D)
    (hw : ∀ z ∈ L, ∀ x ∈ z.2.rows, ∀ y ∈ z.2.cols, z.1 ≤ w (x,y))
    (S : Finset (R × C)) (hs : Good A ρ σ S) :
    ∃ T : Finset (R × C), Good A ρ σ T ∧
      energy A L ≤ (2 * D + 1 : ℝ) *
        (S.card * mass L + 4 / 3 * ((∑ e ∈ T, w e) - ∑ e ∈ S, w e)) := by
  classical
  induction L generalizing S with
  | nil => exact ⟨S, hs, by simp [energy, mass]⟩
  | cons z L ih =>
    have hz : z ∈ z :: L := List.mem_cons_self ..
    have hs' := List.pairwise_cons.mp h
    have hn' := fun y hy => hn y (List.mem_cons_of_mem z (l := L) hy)
    have hb := lower_levels z.1 (hn _ hz) L hs'.2 hs'.1 hn'
    obtain ⟨T, hg, hst, hlim, hr⟩ := good_step A ρ σ D z.2 (ht _ hz) S hs
    obtain ⟨U, hU, hi⟩ := ih hs'.2 hn'
      (fun y hy => ht y (List.mem_cons_of_mem _ hy))
      (fun y hy => hw y (List.mem_cons_of_mem _ hy)) T hg
    refine ⟨U,hU,?_⟩
    have hcard : (S.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hst
    have hlever := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hcard)
    have hpay := step_charge z.1 z.2 S T w (hw z hz) hst hlim
    have hr' : ((z.2.mat A).rank : ℝ) ≤ (2 * D + 1 : ℝ) * T.card := by exact_mod_cast hr
    have hgap : (T.card : ℝ) * z.1 + (T.card * mass L +
        4 / 3 * ((∑ e ∈ U, w e) - ∑ e ∈ T, w e)) ≤
        S.card * (z.1 + mass L) + 4 / 3 * ((∑ e ∈ U, w e) - ∑ e ∈ S, w e) := by
      linarith
    have he : energy A (z :: L) = z.1 * ((z.2.mat A).rank : ℝ) + energy A L := by simp [energy]
    have hm : mass (z :: L) = z.1 + mass L := by simp [mass]
    rw [he, hm]
    refine (add_le_add (mul_le_mul_of_nonneg_left hr' (hn _ hz)) hi).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hgap
      (show 0 ≤ (2 * D + 1 : ℝ) by positivity))
    ring

/-- Independent pairs from different scales, in one nonsingular minor. -/
theorem weighted_minor (A : Matrix R C K) (ρ : R → I) (σ : C → J)
    (D : ℕ) (w : R × C → ℝ) (L : List (ℝ × Pool R C))
    (h : Separated L) (hn : ∀ z ∈ L, 0 ≤ z.1)
    (ht : ∀ z ∈ L, z.2.thin ρ σ D)
    (hw : ∀ z ∈ L, ∀ x ∈ z.2.rows, ∀ y ∈ z.2.cols, z.1 ≤ w (x,y)) :
    ∃ T : Finset (R × C), Good A ρ σ T ∧
      energy A L ≤ (2 * D + 1 : ℝ) * (4 / 3 * ∑ e ∈ T, w e) := by
  obtain ⟨T,hT,he⟩ := schedule_from A ρ σ D w L h hn ht hw ∅ (good_empty A ρ σ)
  exact ⟨T,hT, by simpa using he⟩

end
end PhasePrices.SquareRepair
