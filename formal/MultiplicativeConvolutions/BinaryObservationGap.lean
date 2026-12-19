import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.Compact

/-! A separating binary event gives a positive uniform information gap
for the fair bit, with no dependence on the fine observation alphabet. -/
noncomputable section
namespace MultiplicativeConvolutions.BinaryObservationGap

open Set Real Topology

def binaryMixtureGap (p q : ℝ) : ℝ :=
  binEntropy ((p+q)/2)-(binEntropy p+binEntropy q)/2

theorem continuous_binaryMixtureGap : Continuous (fun x : ℝ×ℝ=>binaryMixtureGap x.1 x.2) := by
  unfold binaryMixtureGap
  exact (binEntropy_continuous.comp ((continuous_fst.add continuous_snd).div_const 2)).sub
    (((binEntropy_continuous.comp continuous_fst).add (binEntropy_continuous.comp continuous_snd)).div_const 2)

theorem binaryMixtureGap_pos {p q : ℝ} (hp : p∈Icc (0:ℝ) 1) (hq : q∈Icc (0:ℝ) 1) (hne : p≠q) :
    0<binaryMixtureGap p q := by
  have hh := strictConcave_binEntropy.2 hp hq hne
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hh
  have he : (1/2:ℝ)*p+1/2*q=(p+q)/2 := by ring
  rw [he] at hh
  unfold binaryMixtureGap
  linarith only [hh]

theorem uniform_binaryMixtureGap {δ : ℝ} (hδ : 0<δ) :
    ∃ c : ℝ,0<c ∧ ∀ p∈Icc (0:ℝ) 1,∀ q∈Icc (0:ℝ) 1,δ≤|p-q|→c≤binaryMixtureGap p q := by
  let K := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)∩{x : ℝ×ℝ | δ≤|x.1-x.2|}
  have hC : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd)))
  by_cases hN : K.Nonempty
  · obtain ⟨x,hx,hMin⟩ := hC.exists_isMinOn hN continuous_binaryMixtureGap.continuousOn
    have hne : x.1≠x.2 := by
      intro h
      have hd := hx.2
      change δ≤|x.1-x.2| at hd
      rw [h,sub_self,abs_zero] at hd
      exact not_le_of_gt hδ hd
    exact ⟨binaryMixtureGap x.1 x.2,binaryMixtureGap_pos hx.1.1 hx.1.2 hne,
      fun p hp q hq hd=>hMin (show (p,q)∈K from ⟨⟨hp,hq⟩,hd⟩)⟩
  · exact ⟨1,zero_lt_one,fun p hp q hq h=>False.elim (hN ⟨(p,q),⟨⟨hp,hq⟩,h⟩⟩)⟩

end MultiplicativeConvolutions.BinaryObservationGap
