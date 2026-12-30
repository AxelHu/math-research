module

public import PriceWeyr.Dyadic

/-!
# Lower bounds from invisible pairs

One price works at every observation order. The criterion is stated for
any specified class of prices that contains sufficiently small ℓ¹
corrections, with an arbitrary dimension slope. In particular the same
argument applies if an external calibration changes that slope.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

variable {ι M : Type*} [AddCommMonoid M]

/-- Each dyadic degree supplies a pair of distinct singleton columns of
that degree. The pair agrees through all orders up to its degree. -/
def BlindPairs (w : M →+ (ι →₀ ℤ)) (d : ι → ℕ) (obs : ℕ → M → M → Prop) : Prop :=
  ∀ k, ∃ i j x y, i ≠ j ∧ d i = Dyadic.deg k ∧ d j = Dyadic.deg k ∧
    w x = Finsupp.single i 1 ∧ w y = Finsupp.single j 1 ∧
    ∀ h : ℕ, h < Dyadic.deg k → obs h x y

variable {w : M →+ (ι →₀ ℤ)} {F : M →+ ℝ} {d level : ι → ℕ}
variable {b C : ℝ} {obs : ℕ → M → M → Prop} {u : ℕ → ℝ}

theorem BlindPairs.unbounded (p : BlindPairs w d obs) : Unbounded d := by
  intro r
  obtain ⟨k,hk⟩ := exists_nat_gt r
  obtain ⟨i,_,_,_,_,hi,_⟩ := p k
  refine ⟨i, hk.trans_le ?_⟩
  rw [hi]
  exact_mod_cast (Nat.lt_two_pow_self (n := k+1)).le.trans' (Nat.le_succ k)
    |>.trans (Dyadic.deg_ge k)

/-- The total mass required by the construction is at most four times
the target error sum. The conclusion works for every choice of slope. -/
theorem BlindPairs.correction (p : BlindPairs w d obs) (o : Observations w d level obs)
    (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) (hs : Summable u) :
    ∃ a : ι → ℝ, Summable (fun i => |a i|) ∧ (∑' i, |a i|) ≤ 4 * ∑' h, u h ∧
      ∀ (F : M →+ ℝ) (b : ℝ), Expansion w F d b a → ∀ h, u h ≤ worst w F d obs h := by
  choose i j x y hne hi hj hx hy ht using p
  have hinj : Function.Injective i := by
    intro k l h
    apply Dyadic.deg_mono.injective
    rw [← hi, ← hi, h]
  have hout (k : ℕ) : j k ∉ Set.range i := by
    rintro ⟨l, hl⟩
    have he : l = k := Dyadic.deg_mono.injective (by rw [← hi, ← hj, hl])
    exact hne k (he ▸ hl)
  obtain ⟨ha,hb⟩ := Dyadic.coeff_budget hinj hu hm hs
  refine ⟨_, ha, hb, ?_⟩
  intro F b e h
  obtain ⟨k,hl,hr⟩ := exists_nat_pow_near (show 1 ≤ h+1 by omega) (show (1 : ℕ) < 2 by decide)
  have hp : 0 < (Dyadic.deg k : ℝ) := by exact_mod_cast Dyadic.deg_pos k
  have hn : pair (degree d) (w (x k)) = (Dyadic.deg k : ℝ) := by
    rw [hx]
    simp [degree, hi]
  have hxy := ht k h ((Nat.lt_succ_self h).trans (hr.trans_le (Dyadic.deg_ge k)))
  refine le_trans ?_ (e.le_worst o hxy (hn.symm ▸ hp))
  rw [hn, e.difference, map_sub, sub_eq_zero.mpr (o.same hxy), mul_zero, zero_add,
    hx, hy, map_sub, pair_single, pair_single, Dyadic.coeff_apply hinj,
    Dyadic.coeff_zero (hout k), Int.cast_one, one_mul, mul_zero, sub_zero,
    abs_of_nonneg (Dyadic.mass_nonneg hu k), Dyadic.mass, mul_div_cancel_left₀ _ hp.ne']
  exact hm (by omega)

variable {P : (M →+ ℝ) → Prop}

/-- A sufficient realization hypothesis for a specified family of
additive prices. The radius is measured in the ℓ¹ norm. -/
def Realizes (w : M →+ (ι →₀ ℤ)) (d : ι → ℕ) (P : (M →+ ℝ) → Prop) (C : ℝ) : Prop :=
  ∀ a : ι → ℝ, Summable (fun i => |a i|) → (∑' i, |a i|) ≤ C →
    ∃ (F : M →+ ℝ) (b : ℝ), P F ∧ Expansion w F d b a

theorem Realizes.lower (r : Realizes w d P C) (p : BlindPairs w d obs)
    (o : Observations w d level obs) (hu : ∀ h, 0 ≤ u h) (hm : Antitone u)
    (hs : Summable u) (hc : 4 * ∑' h, u h ≤ C) :
    ∃ F, P F ∧ ∀ h, u h ≤ worst w F d obs h := by
  obtain ⟨a,ha,hb,h⟩ := p.correction o hu hm hs
  obtain ⟨F,b,hF,e⟩ := r a ha (hb.trans hc)
  exact ⟨F, hF, h F b e⟩

/-- Quantitative criterion: the requisite mass scales linearly with
the target sum. This is domination from below, not exact equality. -/
theorem domination_iff (p : BlindPairs w d obs) (o : Observations w d level obs)
    (upper : ∀ F, P F → ∃ B, Chart w F d B)
    (r : Realizes w d P C) (hC : 0 < C) (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) :
    (∃ F, P F ∧ ∃ c : ℝ, 0 < c ∧ ∀ h, c * u h ≤ worst w F d obs h) ↔ Summable u := by
  constructor
  · rintro ⟨F,hF,c,hc,hle⟩
    obtain ⟨B, hB⟩ := upper F hF
    have hs := (hB.resolution p.unbounded o).1
    have hs' : Summable (fun h => c * u h) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg hc.le (hu i)) hle hs
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hs'.mul_left c⁻¹
  · intro hs
    let c := C / (1 + 4 * ∑' h, u h)
    have hn : 0 ≤ ∑' h, u h := tsum_nonneg hu
    have hp : 0 < 1 + 4 * ∑' h, u h := by positivity
    have hc : 0 < c := div_pos hC hp
    have bound : 4 * ∑' h, c * u h ≤ C := by
      rw [tsum_mul_left, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le).trans
        (div_mul_cancel₀ C hp.ne').le
    obtain ⟨F,hF,hle⟩ := r.lower p o (fun h => mul_nonneg hc.le (hu h))
      (fun _ _ hij => mul_le_mul_of_nonneg_left (hm hij) hc.le) (hs.mul_left c) bound
    exact ⟨F, hF, c, hc, hle⟩

theorem chart_domination_iff (p : BlindPairs w d obs) (o : Observations w d level obs)
    (span : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1)
    (hC : 0 < C) (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) :
    (∃ F, Chart w F d C ∧ ∃ c : ℝ, 0 < c ∧ ∀ h, c * u h ≤ worst w F d obs h) ↔
      Summable u := by
  refine domination_iff (P := fun F => Chart w F d C) p o (fun _ hF => ⟨C,hF⟩) ?_ hC hu hm
  intro a ha hb
  have e := price_expansion w d 0 ha
  exact ⟨_, 0, e.chart span hb, e⟩

end PhasePrices.Weyr
