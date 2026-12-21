import LatticeDefects.Density

/-! Raising the mark threshold. The right margin and the maximum
multiplicity are counted explicitly. -/

noncomputable section

namespace LatticeDefects

open Finset Real Filter

variable {p q B P : ℕ} {u v σ : ℝ} {z : ArrayLaw}

def advance (a : Site) (i : ℕ) : Site := (a.1+i,a.2)

theorem lift_mark (hz : Orbit p q z) (small : (p : ℝ)*v ≤ 1/2)
    {d : ℕ} (room : v ≤ (p : ℝ)^d * u)
    {a : Site} (ha : u ≤ ‖z a‖) :
    ∃ i : ℕ, i ≤ d ∧ v ≤ ‖z (advance a i)‖ := by
  by_contra no
  have below (i : ℕ) (hi : i ≤ d) : ‖z (advance a i)‖ < v :=
    lt_of_not_ge fun h => no ⟨i,hi,h⟩
  have grow (i : ℕ) (hi : i ≤ d) : ‖z (advance a i)‖ = (p : ℝ)^i * ‖z a‖ := by
    induction i with
    | zero => simp [advance]
    | succ i ih =>
      have h : i ≤ d := by omega
      have bound := (mul_le_mul_of_nonneg_left (below i h).le
        (Nat.cast_nonneg p : (0 : ℝ) ≤ p)).trans small
      have step : z (advance a (i+1)) = p • z (advance a i) := by
        simp only [advance, Nat.cast_succ, ← add_assoc, hz.east]
      rw [step, norm_scale _ bound, ih h, pow_succ', mul_assoc]
  exact (below d le_rfl).not_ge ((grow d le_rfl).symm ▸
    room.trans (mul_le_mul_of_nonneg_left ha (by positivity)))

/-- Each target has at most d+1 possible source sites. The target
square must extend d columns to the right of the source. -/
theorem lift_count (hz : Orbit p q z) (small : (p : ℝ)*v ≤ 1/2)
    {d : ℕ} (room : v ≤ (p : ℝ)^d * u) (c : Site) (n : ℕ) :
    (marks z u c n).card ≤ (marks z v c (n+d)).card * (d+1) := by
  let pre (b : Site) := (range (d+1)).image (fun i : ℕ => (b.1-i,b.2))
  have cover : marks z u c n ⊆ (marks z v c (n+d)).biUnion pre := by
    intro a ha
    obtain ⟨inside,src⟩ := mem_filter.mp ha
    obtain ⟨i,hi,dst⟩ := lift_mark hz small room src
    have hi' : advance a i ∈ box c (n+d) := by
      rw [mem_box] at inside ⊢
      unfold advance
      dsimp
      omega
    exact mem_biUnion.mpr ⟨advance a i,mem_filter.mpr ⟨hi',dst⟩,
      mem_image.mpr ⟨i,mem_range.mpr (by omega),by simp [advance]⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _b ∈ marks z v c (n+d), (d+1) :=
      sum_le_sum fun b _ => by
        unfold pre
        exact card_image_le.trans (card_range _).le
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Packing is only required at the lower threshold. The conclusion
uses any larger fixed threshold up to 1/(2p), at every radius. -/
theorem DenseAt.raise_threshold (dense : DenseAt p q u B P σ)
    (hp : 2 ≤ p) (hu : 0 < u) (huv : u ≤ v) (small : (p : ℝ)*v ≤ 1/2)
    (hs : σ < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : ArrayLaw, Orbit p q z → Packing z u B P →
      ∀ c : Site, v ≤ ‖z c‖ → ∀ N : ℕ, 0 < N →
        a * (N : ℝ)^(2-σ) ≤ ((marks z v c N).card : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp').eventually
    (eventually_ge_atTop (v/u))).exists
  have room : v ≤ (p : ℝ)^d * u := (div_le_iff₀ hu).mp hd
  obtain ⟨a,ha,lim⟩ := dense
  let M := ((2*d+1 : ℕ) : ℝ)
  let V := (((d+1 : ℕ) : ℝ) * (2 : ℝ)^(2-σ))
  have hM : 0 < M := by unfold M; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨min (a/V) (M^(2-σ))⁻¹,by positivity,?_⟩
  intro z hz pack c hc N hn
  have hexp : 0 ≤ 2-σ := by linarith
  by_cases h : N ≤ 2*d+1
  · have mark : c ∈ marks z v c N := mem_filter.mpr ⟨mem_box.mpr (by omega),hc⟩
    have one : (1 : ℝ) ≤ ((marks z v c N).card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨c,mark⟩ : 1 ≤ (marks z v c N).card)
    calc
      _ ≤ (M^(2-σ))⁻¹ * M^(2-σ) := mul_le_mul (min_le_right _ _)
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) hexp)
        (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ _ := one
  · let n := N-d
    have hn' : 0 < n := by unfold n; omega
    have height : (N : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show N ≤ 2*n from by unfold n; omega)
    have hcount := lift_count hz small room c n
    rw [show n+d=N from by unfold n; omega] at hcount
    have budget : a * (n : ℝ)^(2-σ) ≤
        ((marks z v c N).card : ℝ) * ((d+1 : ℕ) : ℝ) :=
      (lim z hz pack c (huv.trans hc) n hn').trans (by exact_mod_cast hcount)
    refine le_trans (mul_le_mul (min_le_left _ _)
      (Real.rpow_le_rpow (by positivity) height hexp) (by positivity) (by positivity)) ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ hV]
    unfold V
    nlinarith [mul_le_mul_of_nonneg_right budget
      (by positivity : 0 ≤ (2 : ℝ)^(2-σ))]

end LatticeDefects
