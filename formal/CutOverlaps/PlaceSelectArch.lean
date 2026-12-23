import CutOverlaps.PlaceSelectStable

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {D : Finset Mat} {v : Place} {X : Mat}

theorem recur (ι : ℂ →+* ℂ) (ev : ∀ z, v z = ‖ι z‖)
    (h : X ∈ words D) (good : Limited v D) {δ : ℝ} (p : 0 < δ) :
    ∃ n m : ℕ, n < m ∧ mag v (X^n - X^m) < δ := by
  obtain ⟨C,bound⟩ := good
  have hc := (mag_nn v X).trans (bound X h)
  let s (n : ℕ) (i : Fin 2 × Fin 2) := ι ((X^n) i.1 i.2)
  have ok (n : ℕ) : s n ∈ Metric.closedBall 0 C := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hc]
    intro i
    exact ev _ ▸ mag_le.mp (bound _ (pow_mem h n)) i.1 i.2
  obtain ⟨a,_,f,hf,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq ok
  have t := lim.dist (lim.comp (tendsto_add_atTop_nat 1))
  rw [dist_self] at t
  obtain ⟨k,hk⟩ := (t.eventually (gt_mem_nhds p)).exists
  change dist (s (f k)) (s (f (k+1))) < δ at hk
  rw [dist_eq_norm,pi_norm_lt_iff p] at hk
  refine ⟨f k,f (k+1),hf (Nat.lt_succ_self _),mag_lt fun i j => ?_⟩
  rw [ev,sub_apply,map_sub]
  exact hk (i,j)

theorem stable_arch (ι : ℂ →+* ℂ) (ev : ∀ z, v z = ‖ι z‖)
    (ok : ∀ Y ∈ D, Signed Y) (h : X ∈ words D) (good : Limited v D) : Stable v D X⁻¹ := by
  intro L R B bound
  by_contra! gap
  obtain ⟨C,c⟩ := good
  have hc := (mag_nn v X).trans (c X h)
  set K := 8 * mag v L * C * mag v R
  have nn : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (mag_nn _ _)) hc) (mag_nn _ _)
  have pp : 0 < K+1 := by linarith
  set δ := (mag v (L*X⁻¹*R) - B) / (K+1)
  have pd : 0 < δ := div_pos (sub_pos.mpr gap) pp
  obtain ⟨n,m,nm,small⟩ := recur ι ev h ⟨C,c⟩ pd
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le nm
  have a := Signed.word ok (pow_mem h (n+1))
  have b := Signed.word ok (pow_mem h n)
  have eq : X⁻¹ - X^d = (X^(n+1))⁻¹ * (X^n - X^(n+1+d)) := by
    rw [mul_sub,pow_add X (n+1) d,adj_assoc a.ne,pow_succ,Matrix.mul_inv_rev,
      mul_assoc,adj b.ne,mul_one]
  have ins : mag v (X⁻¹-X^d) ≤ 2*C*δ := by
    rw [eq]
    exact mag_prod ((a.inverse_size v).trans_le (c _ (pow_mem h _))) small.le
  have all : mag v (L*X⁻¹*R - L*X^d*R) ≤ K*δ := by
    rw [← sub_mul, ← mul_sub]
    refine (mag_prod (mag_prod (le_refl (mag v L)) ins) (le_refl (mag v R))).trans_eq ?_
    unfold K
    ring
  have k := (mag_sum v (L*X⁻¹*R) (L*X^d*R)).trans (add_le_add all (bound _ (pow_mem h _)))
  have exactδ : δ*(K+1) = mag v (L*X⁻¹*R) - B := div_mul_cancel₀ _ pp.ne'
  linarith

end CutOverlaps.PlaceSelect
