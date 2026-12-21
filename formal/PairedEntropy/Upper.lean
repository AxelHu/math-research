import PairedEntropy.Trees

/-! Total upper entropy from one reciprocal count per step and three expected bad-step sums. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K] {J l m : ℕ}
  (T : Tilt Ω I J) (A : Plan l m J) (Y : ℕ → ℕ → Ω → K)

theorem polar_sum (hd : 0 < T.delta) {D C ε p : ℝ} (noise : Ω → Prop)
    (hD : 0 ≤ D) (hc : 0 ≤ C) (hf : Fanout T.cell J (exp D))
    (hy : Angular Y l m D) (hp : Polar T A Y hd noise ε p C) :
    HX A (T.law hd) T.cell + HY (T.law hd) Y l m ≤
      ↑(l*m:ℕ)*(2*log 2 + C) +
      D*(∑ i ∈ range J, (T.law hd).mass (light T.μ T.cell p i)) +
      3*D*(∑ i ∈ range J, (T.law hd).mass (T.unstable ε i)) +
      2*D*(∑ i ∈ range J, (T.law hd).mass (wrong T noise p i)) := by
  let Q := T.law hd
  let M i := Q.mass (light T.μ T.cell p i)
  let U i := Q.mass (T.unstable ε i)
  let W i := Q.mass (wrong T noise p i)
  have hu (v) (hv : v ∈ visits l m) :
      chargeX Q T.cell (A.atStep v) + chargeY Q Y v ≤
        2*log 2 + C + D*M (A.atStep v) + 3*D*U (A.atStep v) + 2*D*W (A.atStep v) := by
    obtain ⟨hi,hj⟩ := visit.mp hv
    have hs := A.bound v hv
    exact pair_upper Q T.μ _ _ _ _ _ _ _ (T.ac hd) hc hD (T.nested _ _ (Nat.le_succ _) hs)
      (hy.nested _ hi _ _ (Nat.le_succ _) hj) (branches T hf _ hs) (hy.fanout _ hi _ hj) (hp v hv)
  rw [HX,HY,mul_add _ (2*log 2) C]
  have hs := sum_le_sum hu
  simp only [sum_add_distrib, sum_const, visit_count, nsmul_eq_mul,← mul_sum] at hs
  exact hs.trans (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (A.charge M fun _ => Q.mass_nonneg _) hD))
    (mul_le_mul_of_nonneg_left (A.charge U fun _ => Q.mass_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left (A.charge W fun _ => Q.mass_nonneg _) (by positivity)))

theorem wrong_mass (noise : Ω → Prop) {p : ℝ} (hp : 0 < p) (i : ℕ) :
    T.μ.mass (wrong T noise p i) ≤ T.μ.mass noise / (p/2) := by
  have h (x) : 0 ≤ T.μ.conditional (T.cell i) (fun y => mark (noise y)) x := by
    rw [Law.conditional, Law.ev_indicator]
    exact Law.mass_nonneg _ _
  have ht := markov T.μ _ h (half_pos hp)
  rwa [Law.ev_conditional,Law.ev_indicator] at ht

theorem wrong_charge (hd : 0 < T.delta) (noise : Ω → Prop) {p B w : ℝ}
    (hp : 0 < p) (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (hw : T.μ.mass noise ≤ w) :
    (∑ i ∈ range J, (T.law hd).mass (wrong T noise p i)) ≤
      J*(B/T.delta*(w/(p/2))) := by
  have h := sum_le_sum (s:=range J) fun i _ => (T.mass_control hd hb _).trans
    (mul_le_mul_of_nonneg_left ((wrong_mass T noise hp i).trans
      (div_le_div_of_nonneg_right hw (half_pos hp).le)) (div_nonneg hB.le hd.le))
  rwa [sum_const,card_range,nsmul_eq_mul] at h

end PairedEntropy
