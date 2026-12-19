import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A uniform lower cutoff for the exact number of nonzero blocks of
the adjoint spatial projection. The number is preserved, rather than
replaced by an arbitrary positive fraction of blocks. -/
noncomputable section
namespace PeakFlat.UniformStrongBlockCount
open Metric Finset

variable {V W J : Type*} [Fintype J]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
local instance : DecidableEq J := Classical.decEq J

theorem uniform_many_large_blocks (B : J→W→L[ℝ] V) (b : ℕ)
    (hB : ∀ x≠0,∃ G : Finset J,b≤G.card ∧ ∀ i∈G,B i x≠0) :
    ∃ c>0,∀ x,∃ G : Finset J,b≤G.card ∧ ∀ i∈G,c*‖x‖≤‖B i x‖ := by
  classical
  let S := {D : Finset J // D.card<b}
  let e (D : S) (x : W) := ∑ i ∈ (univ\D.1),‖B i x‖
  have hPos (D : S) (x : W) (hx : x≠0) : 0<e D x := by
    obtain ⟨G,hG,hG'⟩ := hB x hx
    have hSub : ¬ G⊆D.1 := fun hs=>not_lt_of_ge (hG.trans (card_le_card hs)) D.2
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hSub
    apply Finset.sum_pos' (fun j _=>norm_nonneg (B j x))
    exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi'⟩,norm_pos_iff.mpr (hG' i hi)⟩
  have hMin (D : S) : ∃ q>0,∀ x,q*‖x‖≤e D x := by
    have hCont : Continuous (e D) := by unfold e; fun_prop
    have hNon : (sphere (0:W) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨y,hy,hY⟩ := (isCompact_sphere (0:W) 1).exists_isMinOn hNon hCont.continuousOn
    have hy' : ‖y‖=1 := mem_sphere_zero_iff_norm.mp hy
    refine ⟨e D y,hPos D y (norm_pos_iff.mp (by rw [hy']; exact zero_lt_one)),fun x=>?_⟩
    by_cases hzero : x=0
    · subst x
      simp [e]
    · have hx := norm_pos_iff.mpr hzero
      let x' := (‖x‖⁻¹:ℝ) • x
      have hNx : ‖x'‖=1 := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
      have h : e D y≤e D x' := hY (mem_sphere_zero_iff_norm.mpr hNx)
      have he : e D x'=‖x‖⁻¹*e D x := by
        simp only [e,x',map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),Finset.mul_sum]
      rw [he] at h
      simpa only [mul_comm] using (le_inv_mul_iff₀ hx).mp h
  choose q hq hqL using hMin
  let δ := (1+∑ D : S,(q D)⁻¹)⁻¹
  have hden : 0<1+∑ D : S,(q D)⁻¹ := by
    have HH : 0≤∑ D : S,(q D)⁻¹ := Finset.sum_nonneg (fun D _=>inv_nonneg.mpr (hq D).le)
    linarith
  have hδ : 0<δ := inv_pos.mpr hden
  have hδq (D : S) : δ≤q D := by
    have H : (q D)⁻¹≤∑ E : S,(q E)⁻¹ :=
      Finset.single_le_sum (fun E _=>inv_nonneg.mpr (hq E).le) (mem_univ D)
    calc
      _ ≤ ((q D)⁻¹)⁻¹ := (inv_le_inv₀ hden (inv_pos.mpr (hq D))).2 (by linarith)
      _ = _ := inv_inv _
  let c := δ/((Fintype.card J:ℝ)+1)
  have hc : 0<c := div_pos hδ (by positivity)
  have hC : (Fintype.card J:ℝ)*c<δ := by
    dsimp [c]
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith only [hδ]
  refine ⟨c,hc,fun x=>?_⟩
  by_cases hx : x=0
  · subst x
    refine ⟨univ,?_ ,fun i _=>by simp⟩
    obtain ⟨z,hz⟩ : ∃ (z:W),z≠0 := exists_ne (0:W)
    obtain ⟨G,hG,_⟩ := hB z hz
    simpa only [Finset.card_univ] using hG.trans (Finset.card_le_univ G)
  · let G := univ.filter (fun i=>c*‖x‖≤‖B i x‖)
    refine ⟨G,?_ ,fun i hi=>(Finset.mem_filter.mp hi).2⟩
    by_contra! hs
    let D : S := ⟨G,hs⟩
    have hLo := (mul_le_mul_of_nonneg_right (hδq D) (norm_nonneg x)).trans (hqL D x)
    have hHi : e D x≤(Fintype.card J:ℝ)*c*‖x‖ := by
      change ∑ i ∈ (univ\G),‖B i x‖≤_
      calc
        _ ≤ ∑ _ ∈ (univ\G),c*‖x‖ := Finset.sum_le_sum fun i hi=>by
          have H : ¬c*‖x‖≤‖B i x‖ := fun H=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,H⟩)
          exact (lt_of_not_ge H).le
        _ = ((univ\G).card:ℝ)*(c*‖x‖) := by simp only [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
    exact (not_lt_of_ge (hLo.trans hHi)) (mul_lt_mul_of_pos_right hC (norm_pos_iff.mpr hx))

#print axioms uniform_many_large_blocks
end PeakFlat.UniformStrongBlockCount
