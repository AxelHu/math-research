import CutOverlaps.GroupGainReading

/-! From one entropy increment to the stationary finite word test.
The middle words, selector law, number of groups, retention mass,
length multiplier and all cut counts are chosen before the precision.
Only the three free block lengths and the positions vary with it. -/

noncomputable section
open MeasureTheory Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.GroupGain
open Components Angles Phase Line Dictionary Cells Geometric

private theorem width_bound {b D L : ℕ} (l n : ℕ) (bound : b ≤ D*L) (large : 1 ≤ L) :
    span (width b l) n ≤ n*(3*D+l)*L := by
  rw [span_eq,mul_assoc,add_mul,mul_assoc]
  unfold width
  exact Nat.mul_le_mul_left _ (by have := Nat.le_mul_of_pos_right l large; omega)

private theorem absorb {L : ℕ} {ε a d : ℝ}
    (h : (1-3*(ε/4))*L ≤ a) (t : a ≤ d + loss 7) (m : loss 7 ≤ (ε/4)*L) :
    ((Fintype.card Unit:ℝ)-ε)*L ≤ d := by
  rw [Fintype.card_unit,Nat.cast_one]
  linarith only [h,t,m]

universe u
variable {U : Type u} [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    [Nonempty U] {f : U → ℝ → ℝ} {l : ℕ}

theorem grouped_angles (r : Realized f segment Unit) (p : Process U) (hp : p.Positive)
    (W : Bool → Word U l) (ne : W false ≠ W true) (h : Hypothesis r p W) :
    FiniteAngles p r.observation (modulus ℝ) := by
  intro ε he
  have hd : 0 < ε/4 := by positivity
  obtain ⟨c,hc,groups⟩ := h (ε/4) hd
  haveI := selector_prob p W hp
  obtain ⟨n,hn,enough⟩ := independent_biased.{u,u} (selectorLaw p W)
    (selector_pos p W hp) hd hc
  obtain ⟨D,blocks⟩ := groups n hn
  have positive : 0 < ((kept p W)^n).toReal :=
    ENNReal.toReal_pos (pow_ne_zero _ (kept_pos p W hp).ne')
      (ENNReal.pow_ne_top (kept_ne_top p W))
  refine ⟨_,positive,n*(3*D+l),4*n,?_⟩
  have later : ∀ᶠ L : ℕ in atTop, loss 7 ≤ (ε/4)*L := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (loss 7/(ε/4)))] with L hl
    exact (div_le_iff₀' hd).mp hl
  filter_upwards [enough,blocks,later,eventually_ge_atTop 1] with L boost data margin large
  obtain ⟨b,bound,Z,inc,near,accurate⟩ := data
  have e := boost ((marginal p b).prod (marginal p b)) (marginal p b) Z inc
  refine ⟨⟨span (width b l) n,width_bound l n bound large,cuts b l n,retained W b n,
    ?_,marks W b n,together r W ne near,?_⟩⟩
  · rw [measureReal_def,(screen p W hp ne b n).1]
  · intro y
    obtain ⟨t,good⟩ := accurate y
    exact absorb e (observed r p W hp ne Z y t good) margin

end CutOverlaps.GroupGain
