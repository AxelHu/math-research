import ConditionalPowers.OriginalDustNull
import ConditionalPowers.OriginalDustLattice
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic
noncomputable section
open Set Filter Topology Metric MeasureTheory Function
open scoped ENNReal
namespace ConditionalPowers.OriginalDustBaire
open OriginalDustSource OriginalDustLattice
def A(H:ℕ):Set ℝ:=interior {s:ℝ|∃ (n M:ℕ),0<n ∧ 0<M ∧ M^H≤4^n ∧ Burst s n M}
def B(H:ℕ):Set ℝ:={s:ℝ|volume (K s)<ENNReal.ofReal (1/((H:ℝ)+1))} ∪ (Icc 1 2)ᶜ
theorem bOpen (H:ℕ):IsOpen (B H):=(OriginalDustNull.opened _).union isClosed_Icc.isOpen_compl
theorem bDense (H:ℕ):Dense (B H):=by
  rw [Metric.dense_iff];intro t ε hε
  by_cases mem:t∈Icc (1:ℝ) 2
  · obtain ⟨s,close,n,_,fail⟩:=OriginalDustAlignment.dense_bad mem.1 mem.2 hε
    refine ⟨s,by simpa [mem_ball,Real.dist_eq] using close,Or.inl ?_⟩
    change volume (K s)<_
    rw [OriginalDustNull.zero (t:=s) (n:=n) fail];exact ENNReal.ofReal_pos.mpr (by positivity)
  · exact ⟨t,mem_ball_self hε,Or.inr mem⟩
def R:Set ℝ:=⋂ H:ℕ,A H ∩ B H
theorem residualDense:Dense R:=dense_iInter_of_isOpen (fun H=>(@isOpen_interior ℝ _ _).inter (bOpen H)) (fun H=>(abundant H).inter_of_isOpen_right (bDense H) (bOpen H))
theorem read {t:ℝ} (ht:t∈Icc (1:ℝ) 2) (h:t∈R):
    volume (K t)=0 ∧ ∀ H:ℕ,∃ n M:ℕ,0<n ∧ 0<M ∧ M^H≤4^n ∧ Burst t n M:=by
  have both:=mem_iInter.mp h
  constructor
  · have fin:volume (K t)≠∞:=(compact t).measure_lt_top.ne
    by_contra nz
    obtain ⟨H,lt⟩:=exists_nat_one_div_lt (ENNReal.toReal_pos nz fin)
    have sm:volume (K t)<ENNReal.ofReal (1/((H:ℝ)+1)):=(show _ ∨ t∉Icc (1:ℝ) 2 from (both H).2).resolve_right (not_not_intro ht)
    have rl:=ENNReal.toReal_mono ENNReal.ofReal_ne_top sm.le
    rw [ENNReal.toReal_ofReal (by positivity)] at rl
    linarith
  · intro H;exact interior_subset (s:={s:ℝ|∃ n M:ℕ,0<n ∧ 0<M ∧ M^H≤4^n ∧ Burst s n M}) (both H).1
theorem choose:∃ t∈Ioo (1:ℝ) 2,volume (K t)=0 ∧ ∀ H:ℕ,∃ n M:ℕ,0<n ∧ 0<M ∧ M^H≤4^n ∧ Burst t n M:=by
  obtain ⟨t,mem,hr⟩:=residualDense.inter_open_nonempty (Ioo (1:ℝ) 2) isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
  exact ⟨t,mem,read ⟨mem.1.le,mem.2.le⟩ hr⟩
#print axioms choose
end ConditionalPowers.OriginalDustBaire
