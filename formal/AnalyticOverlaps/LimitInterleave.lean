import AnalyticOverlaps.LimitSegments

/-! Telescoping through all target slots. A representative spelling
defines the row product on actual targets. Changing the representatives
has zero cost, by the same estimate. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ : Type} {A : ℕ → Type} [∀ n, MetricSpace (A n)]
variable {π : ∀ n, Row Λ n → A n} {n K k : ℕ}

theorem TwoPieces.row (h : TwoPieces π)
    (g : Row (Row Λ (K*n)) (k-1)) (u v : Row (Row Λ n) k) :
    dist (π _ ((readRow Λ n K k).symm (u,g))) (π _ ((readRow Λ n K k).symm (v,g))) ≤
      ∑ i, dist (π n (u i)) (π n (v i)) := by
  let mix := fun (j : ℕ) (i : Fin k) => if i.val < j then v i else u i
  let path := fun j => π _ ((readRow Λ n K k).symm (mix j,g))
  have h0 : mix 0 = u := by funext i; simp [mix]
  have hk : mix k = v := by funext i; simp [mix, i.isLt]
  have hstep (i : Fin k) : dist (path i.val) (path (i.val+1)) ≤
      dist (π n (u i)) (π n (v i)) := by
    have hs : ∀ j, j ≠ i → mix i.val j = mix (i.val+1) j := by
      intro j hj
      have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
      have hi : j.val < i.val ↔ j.val < i.val+1 := by omega
      simp only [mix, hi]
    have hb := h.slot g (mix i.val) (mix (i.val+1)) i hs
    exact hb.trans_eq (by simp [mix])
  have hpath := dist_le_range_sum_dist path k
  rw [← Fin.sum_univ_eq_sum_range (fun i => dist (path i) (path (i+1))) k] at hpath
  have endpts : path 0 = π _ ((readRow Λ n K k).symm (u,g)) ∧
      path k = π _ ((readRow Λ n K k).symm (v,g)) := by simp only [path, h0, hk, and_self]
  rw [← endpts.1, ← endpts.2]
  exact hpath.trans (sum_le_sum fun i _ => hstep i)

def assemble (hπ : ∀ n, Function.Surjective (π n)) (K : ℕ) : Joins Λ A K :=
  fun n r x => π _ ((readRow Λ n K (width r)).symm
    (Function.surjInv (hπ n) ∘ x.1,x.2))

theorem TwoPieces.fits (h : TwoPieces π) (hπ : ∀ n, Function.Surjective (π n))
    (n K r : ℕ) : Fits (π n) (π _) (assemble hπ K n r) where
  read := by
    intro w
    obtain ⟨⟨u,g⟩, rfl⟩ := (readRow Λ n K (width r)).symm.surjective w
    simp only [readProducts, Function.comp_apply, Equiv.apply_symm_apply, products, assemble]
    apply dist_le_zero.mp
    apply (h.row g u (Function.surjInv (hπ n) ∘ (π n ∘ u))).trans
    simp [Function.surjInv_eq]
  dist_le := by
    intro u v g
    exact (h.row g (Function.surjInv (hπ n) ∘ u) (Function.surjInv (hπ n) ∘ v)).trans_eq
      (by simp [Function.surjInv_eq])

end AnalyticOverlaps.Limit
