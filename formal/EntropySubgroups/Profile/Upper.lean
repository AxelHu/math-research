import EntropySubgroups.Loss.Cyclic
import EntropySubgroups.Profile.Minimum

/-!
# A strict upper bound for the minimum sum entropy

Choose a pair of adjacent subgroups straddling the larger threshold.
Their distance from it can be measured along a chain through a subgroup
attaining the minimum in the definition of separation.
-/

noncomputable section

open Real
namespace EntropySubgroups.Profile
open Section Loss

variable {G : Type*} [AddCommGroup G] [Fintype G] {c C u v : ℝ}

private theorem upper_step (hc : 0 < c) (hc' : c ≤ 1/32) (hC : 0 < C)
    (ho : OrderedBound c C) (S : Step G) (hvu : v ≤ u) (ha : S.a ≤ u) (hb : u ≤ S.b)
    (hd : min (u-S.a) (S.b-u) ≤ sep G u) :
    minimum G u v + discount c C u v (sep G u) ≤ bench u v := by
  have hmax : u + discount c C u v (sep G u) ≤ bench u v := by
    simpa only [max_eq_left hvu] using discount_max (u := u) (v := v) (R := sep G u) hc hc' hC
  rcases le_or_gt v S.a with hlow | hlow
  · obtain ⟨X,Y,hx,hy,he,hf,hg⟩ := S.below ha hb hlow
    have h := minimum_le hx hy he.ge (hlow.trans hf.ge)
    exact (add_le_add (h.trans hg.le) le_rfl).trans hmax
  rcases hb.eq_or_lt with htop | htop
  · obtain ⟨X,Y,hx,hy,he,hf,hg⟩ := uniform_pair S.W
    have hi : u = log (Nat.card S.W) := htop
    have h := minimum_le hx hy (hi.trans he.symm).le (hvu.trans (hi.trans hf.symm).le)
    exact (add_le_add (h.trans (hg.trans hi.symm).le) le_rfl).trans hmax
  have hlo : 0 < v-S.a := sub_pos.mpr hlow
  have hlt : v-S.a ≤ u-S.a := by linarith only [hvu]
  have hup : u-S.a < log S.p := by rw [← S.width]; linarith only [htop]
  have hh : min (max (u-S.a) (v-S.a)) (log S.p-max (u-S.a) (v-S.a)) ≤ sep G u := by
    rw [max_eq_left hlt, ← S.width, sub_sub_sub_cancel_right]
    exact hd
  obtain ⟨x,y,hx,hy,he,hf,hg⟩ :=
    cyclic_pair ho S.p (hlo.trans_le hlt) hup hlo (hlt.trans_lt hup) (sep_nonneg G u) hh
  obtain ⟨X,Y,hX,hY,hE,hF,hG⟩ := S.lift_pair hx hy
  rw [he, add_sub_cancel] at hE
  rw [hf, add_sub_cancel] at hF
  have hm := minimum_le hX hY hE.ge hF.ge
  have he' := bench_shift (u-S.a) (v-S.a) S.a
  rw [add_sub_cancel, add_sub_cancel] at he'
  have hf' := discount_shift c C (u-S.a) (v-S.a) (sep G u) S.a
  rw [add_sub_cancel, add_sub_cancel] at hf'
  rw [hf', he']
  linarith only [hm, hG, hg]

private theorem upper_ordered (hc : 0 < c) (hc' : c ≤ 1/32) (hC : 0 < C)
    (ho : OrderedBound c C) (hu : 0 ≤ u) (hvu : v ≤ u) (ht : u ≤ log (Nat.card G)) :
    minimum G u v + discount c C u v (sep G u) ≤ bench u v := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · have he : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hG, inferInstance⟩
    rw [he, Nat.cast_one, log_one] at ht
    obtain ⟨X,Y,hx,hy,hX,hY,h⟩ := zero_pair G
    have hm := minimum_le hx hy (ht.trans hX.ge) ((hvu.trans ht).trans hY.ge)
    exact (add_le_add (hm.trans (h.le.trans (hu.trans (le_max_left _ _)))) le_rfl).trans
      (discount_max hc hc' hC)
  obtain ⟨V,hV⟩ := sep_attained G u
  obtain ⟨S,ha,hb,hd⟩ := exists_step V hu ht hV.le
  exact upper_step hc hc' hC ho S hvu ha hb hd

/-- The same pair of positive constants works for all groups and all thresholds. -/
theorem upper :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (G : Type*) [AddCommGroup G] [Fintype G]
      (u v : ℝ), 0 ≤ u → 0 ≤ v → u ≤ log (Nat.card G) → v ≤ log (Nat.card G) →
      minimum G u v + discount c C u v (sep G (max u v)) ≤ bench u v := by
  obtain ⟨c,C,hc,hc',hC,ho⟩ := ordered
  refine ⟨c,C,hc,hC,?_⟩
  intro G _ _ u v hu hv ht hw
  rcases le_total v u with h | h
  · rw [max_eq_left h]
    exact upper_ordered hc hc' hC ho hu h ht
  · rw [max_eq_right h, minimum_comm G, discount_comm, bench_comm]
    exact upper_ordered hc hc' hC ho hv h hw

end EntropySubgroups.Profile
