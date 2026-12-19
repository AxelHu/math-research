import SemifieldMarkers.ElementaryEndgame
namespace SemifieldMarkers.ElementaryEndgame
open Filter SemifieldMarkers.Progressions
open scoped Topology

theorem manuscript_elementary_eventually_positive (p d : ℕ) (hp : 1 < p) (hd : 1 ≤ d) :
    let η := min (1/2:ℝ) (1/(2:ℝ)^(d-1))
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
      ∀ t s L n r B : ℕ, 0 < r → 1 ≤ B →
        (t:ℝ)+s ≤ c*a → (L:ℝ) ≤ ((p:ℝ)^a)^c → (n:ℝ) ≤ ((p:ℝ)^a)^c →
        ∀ α : ℝ, ((p:ℝ)^a)^(-c) ≤ α →
        let q := (p:ℝ)^a
        let β := (B:ℝ)/(p:ℝ)^t
        let ε := (d:ℝ)*n*q^(r-1)/(q^r-1) + 2*q^(-η)
        let τ := (progressionCap p a (d*(2*t+s)) : ℝ)/q
        0 < α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (L:ℝ)*τ := by
  let η : ℝ := min (1/2:ℝ) (1/(2:ℝ)^(d-1))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1/2 := min_le_left _ _
  obtain ⟨δ,κ,hδ,hκ,hCap⟩ := progression_cap_p_power p hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp1
  let c : ℝ := min (κ/6) (min (η/6) (δ/(4*(d+1:ℝ))))
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcκ : 3*c < κ := by
    have h := min_le_left (κ/6) (min (η/6) (δ/(4*(d+1:ℝ))))
    change c ≤ κ/6 at h
    linarith only [h,hκ]
  have hcη : c ≤ η/6 := (min_le_right _ _).trans (min_le_left _ _)
  have hcδ : c ≤ δ/(4*(d+1:ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have hBudget : 2*(d:ℝ)*c ≤ δ := by
    have h := (le_div_iff₀ (show 0 < (4:ℝ)*(d+1) by positivity)).mp hcδ
    nlinarith only [h,hc0,hd0]
  have hQ : Tendsto (fun a : ℕ => (p:ℝ)^a) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp1
  have hEv := hQ.eventually (eventually_positive_generic c κ (3*d+2) η hcκ (by linarith only [hcη,hη0]))
  have hLarge := hQ.eventually (eventually_ge_atTop (2:ℝ))
  refine ⟨c,hc0,?_⟩
  filter_upwards [hEv,hLarge] with a hCoef hq
  intro t s L n r B hr hB ht hL hn α hα
  dsimp only
  let q := (p:ℝ)^a
  let β := (B:ℝ)/(p:ℝ)^t
  let ε := (d:ℝ)*n*q^(r-1)/(q^r-1)+2*q^(-η)
  let τ := (progressionCap p a (d*(2*t+s)) : ℝ)/q
  have hz : (p:ℝ)^t ≤ q^c := by
    change (p:ℝ)^t ≤ ((p:ℝ)^a)^c
    rw [← Real.rpow_natCast (p:ℝ) t,← Real.rpow_natCast_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by nlinarith only [ht,Nat.cast_nonneg (α := ℝ) s])
  have hβ : q^(-c) ≤ β := by
    have hq0 : 0 < q := pow_pos hp0 _
    rw [Real.rpow_neg hq0.le,← one_div]
    calc
      _ ≤ 1/(p:ℝ)^t := one_div_le_one_div_of_le (pow_pos hp0 _) hz
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hp0.le _)
        exact_mod_cast hB
  have hqr : 0 < q^r-1 := by
    have hlarge : 2 ≤ q^r :=
      hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hq]) (show 1 ≤ r from hr))
    linarith only [hlarge]
  have hε0 : 0 ≤ ε := by
    dsimp only [ε]
    exact add_nonneg (div_nonneg (by positivity) hqr.le) (by positivity)
  have hDegree : ((d*(2*t+s):ℕ):ℝ) ≤ δ*a := by
    push_cast
    have h₂ : 2*(t:ℝ)+s ≤ 2*c*a := by nlinarith only [ht,Nat.cast_nonneg (α := ℝ) s]
    exact (mul_le_mul_of_nonneg_left h₂ hd0).trans (by
      rw [show (d:ℝ)*(2*c*a) = (2*d*c)*a by ring]
      exact mul_le_mul_of_nonneg_right hBudget (Nat.cast_nonneg _))
  have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)
  exact hCoef α β ((p:ℝ)^t) (L:ℝ) ε τ hα hβ (pow_nonneg hp0.le _) hz
    (Nat.cast_nonneg _) hL hε0 (eps_power hq hr hd (by linarith only [hcη,hη1]) hη1 hn)
    hτ0 (hCap a _ hDegree)


end SemifieldMarkers.ElementaryEndgame
