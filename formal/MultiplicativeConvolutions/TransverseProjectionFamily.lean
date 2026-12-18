import MultiplicativeConvolutions.ProjectionGridAmbiguity
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Concrete orthogonal projections onto the complement of a nonzero
displacement, with a uniform matrix row bound and compact parameter set. -/
noncomputable section
namespace MultiplicativeConvolutions.TransverseProjectionFamily
open Set Topology
open MultiplicativeConvolutions.ClockMatrixObservations
open scoped Classical BigOperators

variable {J : Type*} [Fintype J]

def squareMass (z : J→ℝ) : ℝ := ∑ j,(z j)^2

theorem sq_le_squareMass (z : J→ℝ) (j : J) : (z j)^2≤squareMass z := by
  unfold squareMass
  exact Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ j)

theorem squareMass_pos (z : J→ℝ) (j : J) (hz : 0 < |z j|) : 0<squareMass z := by
  exact (sq_pos_of_ne_zero (abs_pos.mp hz)).trans_le (sq_le_squareMass z j)

def transverse (z : J→ℝ) (j k : J) : ℝ :=
  (if j=k then 1 else 0)-z j*z k/squareMass z

theorem transverse_annihilates (z : J→ℝ) (h : 0<squareMass z) : matrixRead (transverse z) z=0 := by
  funext j
  unfold matrixRead transverse
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  have h₁ : (∑ i, (if j=i then (1:ℝ) else 0)*z i)=z j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have h₂ : (∑ i,z j*z i/squareMass z*z i)=z j := by
    calc
      _ = ∑ i,(z j/squareMass z)*(z i)^2 := Finset.sum_congr rfl (fun i _=>by ring)
      _ = z j := by
        rw [←Finset.mul_sum,←squareMass,div_mul_cancel₀ _ h.ne']
  rw [h₁,h₂,sub_self]
  rfl

theorem transverse_entry_abs (z : J→ℝ) (h : 0<squareMass z) (j k : J) :
    |transverse z j k|≤2 := by
  have hz (i : J) : |z i|≤Real.sqrt (squareMass z) := by
    have hI : |z i|^2≤squareMass z := (sq_abs (z i)).trans_le (sq_le_squareMass z i)
    nlinarith only [hI,Real.sq_sqrt h.le,abs_nonneg (z i),Real.sqrt_nonneg (squareMass z)]
  have hZ : |z j| * |z k|≤squareMass z := by
    have H := mul_le_mul (hz j) (hz k) (abs_nonneg _) (Real.sqrt_nonneg _)
    calc
      _ ≤ _ := H
      _ = _ := by rw [←pow_two,Real.sq_sqrt h.le]
  have hQ : |z j*z k/squareMass z|≤1 := by
    rw [abs_div,abs_mul,abs_of_pos h]
    exact (div_le_iff₀ h).mpr (hZ.trans_eq (one_mul _).symm)
  have hd : |(if j=k then 1 else 0:ℝ)|≤1 := by by_cases e : j=k <;> simp [e]
  unfold transverse
  exact (abs_sub _ _).trans (by linarith only [hQ,hd])

theorem transverse_row_bound (z : J→ℝ) (h : 0<squareMass z) (j : J) :
    ∑ k,|transverse z j k|≤((2*Fintype.card J:ℕ):ℝ) := by
  exact (Finset.sum_le_sum fun k _=>transverse_entry_abs z h j k).trans_eq (by
    simp [nsmul_eq_mul,mul_comm])

theorem continuous_squareMass : Continuous (squareMass (J:=J)) := by
  unfold squareMass
  exact continuous_finset_sum _ fun k _=>(continuous_apply k).pow _

theorem continuousOn_transverse (S : Set (J→ℝ)) (hS : ∀ z∈S,0<squareMass z) :
    ContinuousOn (transverse (J:=J)) S := by
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  unfold transverse
  exact continuousOn_const.sub (((continuous_apply j).mul (continuous_apply k)).continuousOn.div
    continuous_squareMass.continuousOn (fun z hz=>(hS z hz).ne'))

def boxAnnulus (d r : ℝ) : Set (J→ℝ) :=
  {z | (∀ j,|z j|≤r) ∧ ∃ j,d≤|z j|}

theorem compact_boxAnnulus (d r : ℝ) : IsCompact (boxAnnulus (J:=J) d r) := by
  let U : Set (J→ℝ) := Set.univ.pi (fun _=>Set.Icc (-r) r)
  let V : Set (J→ℝ) := ⋃ j,{x : J→ℝ | d≤|x j|}
  have hU : IsCompact U := isCompact_univ_pi fun _=>isCompact_Icc
  have hV : IsClosed V :=
    isClosed_iUnion_of_finite (fun j=>isClosed_le continuous_const ((continuous_apply j).abs))
  have h : boxAnnulus (J:=J) d r=U∩V := by
    ext z
    simp only [boxAnnulus,mem_setOf_eq,U,V,mem_inter_iff,Set.mem_univ_pi,mem_Icc,mem_iUnion,abs_le]
  rw [h]
  exact hU.inter_right hV

theorem boxAnnulus_transverse_compact (d r : ℝ) (hd : 0<d) :
    IsCompact (transverse (J:=J) '' boxAnnulus d r) :=
  (compact_boxAnnulus d r).image_of_continuousOn (continuousOn_transverse _ fun z hz=>by
    obtain ⟨j,hj⟩ := hz.2
    exact squareMass_pos z j (hd.trans_le hj))

end MultiplicativeConvolutions.TransverseProjectionFamily
