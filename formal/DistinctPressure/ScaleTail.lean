import DistinctPressure.ScaleMesh

/-!
# Recovering a tail of refinements with leading constant one

Use x = log₂ t. The two scores are B(x), the entropy of the partition
at t, and A(x), the packet information at t. The potential R(x) counts
its nonempty classes. The last separating level is allowed to depend
arbitrarily on the finite law.
-/

noncomputable section

namespace DistinctPressure.Scale

def Margins (ε : ℝ) (s : ℕ) (q ζ : ℝ) : Prop :=
  0 < s ∧ (1 + ε) * ((s : ℝ) + 1) ≤ s * (1 + 2 * ε) ∧
  1 < q ∧ q ^ s = 2 ∧ 0 < ζ ∧ ζ < 1 / 20 ∧ 2 + 6 * ζ ≤ 2 * q * (1 - ζ)

theorem exists_margins {ε : ℝ} (hε : 0 < ε) :
    ∃ s q ζ, Margins ε s q ζ := by
  obtain ⟨s, hs, hcost⟩ := choose_stride hε
  obtain ⟨q, hq, hqs⟩ := choose_ratio hs
  obtain ⟨ζ, hz, hz', hgap⟩ := choose_margin hq
  exact ⟨s, q, ζ, hs, hcost, hq, hqs, hz, hz', hgap⟩

/-- This is the one-level estimate following the row test. -/
def Step (A B R : ℝ → ℝ) (n ε ζ C e : ℝ) : Prop :=
  ∀ x : ℝ, n ≤ x →
    B (2 * x) - B x ≤
      (1 + ε) * (A ((2 + 6 * ζ) * x) - A ((1 - ζ) * x)) +
        C / x ^ 2 + e * (R (2 * x) - R x)

theorem tail {A B R : ℝ → ℝ} {s : ℕ} {ε q ζ C e r H I n : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hm : Margins ε s q ζ)
    (hC : 0 ≤ C) (he : 0 ≤ e)
    (ha : Monotone A) (hb : Monotone B) (hI : ∀ x, A x ≤ I)
    (hr : ∀ x, 0 ≤ R x) (hr' : ∀ x, R x ≤ r)
    (hfin : ∃ t : ℝ, ∀ x, t ≤ x → B x = H)
    (hstep : Step A B R n ε ζ C e) :
    ∀ h : ℝ, n ≤ h →
      H - B (2 * h) ≤ (1 + 2 * ε) * (I - A (h / 2)) +
        4 * C / (3 * h ^ 2) + e * r := by
  intro h hh
  obtain ⟨hs, hcost, hq, hqs, _, hz', hgap⟩ := hm
  have hh' := hn.trans_le hh
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have hc : 0 ≤ 1 + ε := by positivity
  obtain ⟨t, ht⟩ := hfin
  obtain ⟨p, hp⟩ := mesh_large hh' hq t
  let x := mesh h q
  have hlow (i : ℕ) : h ≤ x i := mesh_lower hh' hq i
  have hpos (i : ℕ) : 0 < x i := hh'.trans_le (hlow i)
  have hfirst (i : ℕ) (_hi : i < s + 1) : A (h / 2) ≤ A ((1 - ζ) * x i) := by
    apply ha
    nlinarith only [hz', hlow i, hpos i]
  have hlast (i : ℕ) (hi : i < s) : B (x i) ≤ B (2 * h) := by
    apply hb
    have hx := mesh_mono hh' hq hi.le
    have hxs : mesh h q s = 2 * h := by
      simpa [mesh] using mesh_double hqs h 0
    exact hx.trans_eq hxs
  have hprice (i : ℕ) (_hi : i < s) : C / (x i) ^ 2 ≤ C / h ^ 2 := by
    exact div_le_div_of_nonneg_left hC (by positivity) (by nlinarith [hlow i])
  have hsingle (i : ℕ) (_hi : i < p) :
      B (x (i + s)) - B (x i) ≤
        (1 + ε) * (A ((1 - ζ) * x (i + (s + 1))) - A ((1 - ζ) * x i)) +
          C / x i ^ 2 + e * (R (x (i + s)) - R (x i)) := by
    have hd : x (i + s) = 2 * x i := mesh_double hqs h i
    rw [hd]
    refine le_trans (hstep _ (hh.trans (hlow i))) ?_
    exact add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (ha (mesh_overlap hh' hq hqs hgap i)) _) hc) _) _
  have hsum := finite_comparison
    (fun i => A ((1 - ζ) * x i)) (fun i => B (x i)) (fun i => R (x i))
    (fun i => C / x i ^ 2) s p hc he hfirst (fun _ _ => hI _) hlast
    (fun i _ => (ht (x (p + i)) (hp i)).ge)
    (fun i => hr (x i)) (fun i => hr' (x i))
    (fun i => div_nonneg hC (sq_nonneg _)) hprice (mesh_price hqs h C) hsingle
  have hmain := mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr (hI (h / 2)))
  have hid : 4 * (C / h ^ 2) / 3 = 4 * C / (3 * h ^ 2) := by
    field_simp
  rw [hid] at hsum
  apply le_of_mul_le_mul_left _ hsp
  linarith only [hsum, hmain]

end DistinctPressure.Scale
