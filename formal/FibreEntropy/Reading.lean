import FibreEntropy.SingleFactor

/-!
# Reading all the projections from one bounded set of sites
-/

open Polynomial TwoStrips Real
open scoped Polynomial

namespace FibreEntropy
noncomputable section

variable {ι : Type*} [DecidableEq ι] {F : ι → ℤ[X]} {s : Finset ι}
  {i : ι} {P a d : ℕ} {T x base : ℝ} {Y : GridValues} {l : List (Stage ι)}

theorem read_stage (ha : 2 ≤ a) (hT : 1 ≤ T)
    (hF : ∀ j, Irreducible (F j))
    (hz : (F i).eval 0 ≠ 0) (ho : a = 2 → (F i).eval 1 ≠ 0)
    (hd : 0 < d) (hi : i ∈ s)
    (hv : d ∣ ∏ j ∈ s, values (-(P : ℤ)) F j)
    (hw : ∑ j ∈ s, costs a F j ≤ 8*scale a*T)
    (hU : d.Coprime P) (hcrit : a = 2 → d.Coprime (P+1))
    (hl : Lifts (-(P : ℤ)) (-((a*P+1 : ℕ) : ℤ)) x Y)
    (hx : IntegralReal ((d : ℝ)*x))
    (hs : ∀ q ∈ strips (values (-(P : ℤ)) F) (costs a F) (scale a) T ⟨s,d,i⟩,
      Sound a Y q.1 q.2) :
    IntegralReal ((Stage.nextDen (values (-(P : ℤ)) F) ⟨s,d,i⟩ : ℝ)*x) := by
  let U := -(P : ℤ)
  let V := -((a*P+1 : ℕ) : ℤ)
  let g := ∏ j ∈ s.erase i, F j
  let W := ∑ j ∈ s, costs a F j
  let m := iterations (scale a) W
  let D := Stage.lost (values U F) ⟨s,d,i⟩
  let L := axisLength T (log D / weight a (F i))
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (hF j).ne_zero)
  have hW : W = weight a (F i) + weight a g := by
    unfold g W
    rw [costs_prod a hF, ← s.add_sum_erase (costs a F) hi]
    rfl
  have hD : 0 < D := residual_pos hd _
  have hdiv : (D : ℤ) ∣ (F i).eval U := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Stage.lost_dvd hd hi hv
  have hUV : (a : ℤ)*U = 1+V := by unfold U V; push_cast; ring
  have h₀ : (g.eval U).natAbs = Stage.remainder (values U F) ⟨s,d,i⟩ :=
    values_prod _ _ _
  have hd' : IntegralReal ((D : ℝ) *
      (((g.eval U : ℤ) : ℝ) * ((liftMultiplier a U : ℝ)^m*x))) := by
    have h := clear_projection hd hx (g.eval U) (liftMultiplier a U ^ m)
    rw [h₀, Int.cast_pow] at h
    exact h
  have hkill := kill_projection ha hT hD hUV (hF i) hg hz ho hW hw
    (L := L) rfl (m := m) rfl hdiv hl hd' hs
  rw [← Int.cast_pow] at hkill
  have hunit : IsCoprime (d : ℤ) (liftMultiplier a U ^ m) :=
    multiplier_unit (negative_unit hU) (fun h => grid_unit (hcrit h))
  have h := remove_projection hunit hx hkill
  rw [h₀] at h
  exact h

theorem Plan.read
    (plan : Plan (values (-(P : ℤ)) F) (costs a F) s d base l)
    (ha : 2 ≤ a) (hT : 1 ≤ T)
    (hF : ∀ j, Irreducible (F j))
    (hz : ∀ j, (F j).eval 0 ≠ 0) (ho : ∀ j, a = 2 → (F j).eval 1 ≠ 0)
    (hw : ∑ j ∈ s, costs a F j ≤ 8*scale a*T)
    (hU : d.Coprime P) (hcrit : a = 2 → d.Coprime (P+1))
    (hl : Lifts (-(P : ℤ)) (-((a*P+1 : ℕ) : ℤ)) x Y)
    (hx : IntegralReal ((d : ℝ)*x))
    (hs : ∀ u ∈ l, ∀ q ∈ strips (values (-(P : ℤ)) F) (costs a F) (scale a) T u,
      Sound a Y q.1 q.2) : IntegralReal x := by
  induction plan with
  | nil => simpa using hx
  | @cons s d base i tail hd hi hv hb htail ih =>
    have hp := read_stage ha hT hF (hz i) (ho i) hd hi hv hw hU hcrit hl hx
      (hs _ List.mem_cons_self)
    have hdiv : Stage.nextDen (values (-(P : ℤ)) F) ⟨s,d,i⟩ ∣ d :=
      Nat.gcd_dvd_left d _
    have hw' : ∑ j ∈ s.erase i, costs a F j ≤ 8*scale a*T := by
      rw [← s.add_sum_erase (costs a F) hi] at hw
      exact (le_add_of_nonneg_left (cost_nonneg ha (hF i).ne_zero)).trans hw
    exact ih hw' (Nat.Coprime.of_dvd_left hdiv hU)
      (fun h => Nat.Coprime.of_dvd_left hdiv (hcrit h)) hp
      (fun u hu => hs u (List.mem_cons_of_mem _ hu))

theorem universal_record (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hU : d.Coprime P) (hcrit : a = 2 → d.Coprime (P+1)) :
    ∃ B : Sites, (B.card : ℝ) ≤ 100000000000*side a d^2 ∧
      (∀ p ∈ B, ((p.1+p.2+1 : ℕ) : ℝ) ≤ 40000000*side a d^2) ∧
      ∀ (z : ℝ) (Z : GridValues),
        Lifts (-(P : ℤ)) (-((a*P+1 : ℕ) : ℤ)) z Z →
        IntegralReal ((d : ℝ)*z) →
        (∀ q ∈ B, Sound a Z q.1 q.2) → IntegralReal z := by
  obtain ⟨n,F,h⟩ := exists_family ha hd (negative_unit hU) (fun h => grid_unit (hcrit h))
  obtain ⟨hT,_,hD⟩ := side_bounds ha hd
  have hA : 0 < scale a := by linarith [scale_ge_one ha]
  let v := values (-(P : ℤ)) F
  let w := costs a F
  have hw : ∀ i, 0 < w i := fun i =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (factor_cost ha (h.irr i) (-(P : ℤ))).1
  have hc : ∀ i, scale a ≤ w i ∨ 0 < v i ∧ log (v i) ≤ w i :=
    fun i => (factor_cost ha (h.irr i) (-(P : ℤ))).2
  obtain ⟨l,hl⟩ := exists_plan hw (by omega : 0 < d) h.divides
  refine ⟨record v w (scale a) (side a d) l,
    hl.record_card hA hT hw hc h.small hD,
    hl.record_order hA hT hw hc h.small hD,?_⟩
  intro z Z hz hd' hs
  exact hl.read ha hT h.irr h.zero h.one h.small hU hcrit hz hd'
    (fun u hu q hq => hs q (hl.covers hA hT hw h.small u hu hq))

end
end FibreEntropy
