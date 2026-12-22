import CutOverlaps.PlaneGainReading

/-! From an entropy increment on the planar integer lattice to the
finite polar-angle test. No parameter in the retention fraction,
the length bound or the cut count depends on the precision. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells
open MobiusOverlaps.Cuts Components Angles Phase Geometric

private theorem width_bound {b D L : ℕ} (l n : ℕ) (bound : b ≤ D*L) (large : 1 ≤ L) :
    span (GroupGain.width b l) n ≤ n*(3*D+l)*L := by
  rw [span_eq,mul_assoc,add_mul,mul_assoc]
  unfold GroupGain.width
  exact Nat.mul_le_mul_left _ (by have := Nat.le_mul_of_pos_right l large; omega)

private theorem absorb {L M : ℕ} {ε δ a d : ℝ} (small : δ ≤ ε/4)
    (h : (2-3*δ)*L ≤ a) (t : a ≤ d + surcharge M) (m : surcharge M ≤ δ*L) :
    ((Fintype.card Bool:ℝ)-ε)*L ≤ d := by
  rw [Fintype.card_bool,Nat.cast_ofNat]
  linarith only [h,t,m,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

universe u
variable {E : Set ℂ} {U : Type u} [MeasurableSpace U] [MeasurableSingletonClass U]
    [Fintype U] [Nonempty U] {f : U → ℂ → ℂ} {l : ℕ}

theorem grouped_angles (r : Realized f E Bool) (p : Process U) (hp : p.Positive)
    (W : Bool → Word U l) (ne : W false ≠ W true) (h : Hypothesis r p W) :
    FiniteAngles p r.observation polar := by
  intro ε he
  let δ := min (ε/4) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  have small : δ < 2 := (min_le_right _ _).trans_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨c,hc,groups⟩ := h δ hd small
  haveI := selector_prob p W hp
  obtain ⟨n,hn,enough⟩ := independent.{u,u} (selectorLaw p W)
    (selector_pos p W hp) hd hc
  obtain ⟨D,M,blocks⟩ := groups n hn
  have positive : 0 < ((kept p W)^n).toReal :=
    ENNReal.toReal_pos (pow_ne_zero _ (kept_pos p W hp).ne')
      (ENNReal.pow_ne_top (kept_ne_top p W))
  refine ⟨_,positive,n*(3*D+l),4*n,?_⟩
  have later : ∀ᶠ L : ℕ in atTop, surcharge M ≤ δ*L := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (surcharge M/δ))] with L hl
    exact (div_le_iff₀' hd).mp hl
  filter_upwards [enough,blocks,later,eventually_ge_atTop 1] with L boost data margin large
  obtain ⟨b,bound,Z,inc,near,accurate⟩ := data
  have e := boost ((marginal p b).prod (marginal p b)) (marginal p b) Z inc
  refine ⟨⟨span (GroupGain.width b l) n,width_bound l n bound large,cuts b l n,retained W b n,
    ?_,marks W b n,close_words r W ne near,?_⟩⟩
  · rw [measureReal_def,(screen p W hp ne b n).1]
  · intro y
    obtain ⟨t,good⟩ := accurate y
    exact absorb (min_le_left _ _) e (read_polar r p W hp ne Z y t good) margin

end CutOverlaps.PlaneGain
