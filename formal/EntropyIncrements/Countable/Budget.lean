import EntropyIncrements.GaussData

/-!
# Closure of the scalar budget under passage to a limit

Only a pointwise compactness argument is needed for the auxiliary
quantities. At each time we retain a single subsequence for every label
and every subsequent test. No measurability of these choices is used.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss
open Correlated

section Budget

variable {J : Type*} [Fintype J] {lam : J → ℝ}
    {H : ℕ → ℝ} {L : ℕ → J → ℝ}
    (D : ∀ n, RealData lam (H n) (L n))

theorem budget_eta_le (n : ℕ) (t : ℝ) : (D n).η t ≤ 1 := by
  have h := (D n).budget t
  have hp := sum_nonneg (s := univ)
    (fun j _ => mul_nonneg ((D n).weight j) ((D n).Q_nonneg j t))
  linarith only [h, hp, sq_nonneg ((D n).full.M t - 1/2)]

private theorem budget_subsequence (hQ : ∀ n j t, (D n).Q j t ≤ 1) (t : ℝ) :
    ∃ (e : ℝ) (R : J → ℝ) (k : ℕ → ℕ), 0 ≤ e ∧ (∀ j, 0 ≤ R j) ∧
      Tendsto k atTop atTop ∧ Tendsto (fun n => (D (k n)).η t) atTop (𝓝 e) ∧
      ∀ j, Tendsto (fun n => (D (k n)).Q j t) atTop (𝓝 (R j)) := by
  let seq : ℕ → ℝ × (J → ℝ) := fun n => ((D n).η t, fun j => (D n).Q j t)
  have hseq (n : ℕ) : seq n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : J → ℝ) 1 :=
    ⟨⟨(D n).eta_nonneg t, budget_eta_le D n t⟩,
      ⟨fun j => (D n).Q_nonneg j t, fun j => hQ n j t⟩⟩
  obtain ⟨p, hp, k, hk, hc⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hseq
  exact ⟨p.1, p.2, k, hp.1.1, hp.2.1, hk.tendsto_atTop, hc.fst_nhds,
    tendsto_pi_nhds.mp hc.snd_nhds⟩

theorem budget_limit (hQ : ∀ n j t, (D n).Q j t ≤ 1)
    (x : ℝ → ℝ) (m : J → ℝ → ℝ)
    (hx : ∀ t, Tendsto (fun n => (D n).full.M t) atTop (𝓝 (x t)))
    (hm : ∀ j t, Tendsto (fun n => ((D n).part j).M t) atTop (𝓝 (m j t)))
    (t : ℝ) :
    ∃ (e : ℝ) (R : J → ℝ), 0 ≤ e ∧ (∀ j, 0 ≤ R j) ∧
      (∑ j, lam j * R j) ≤ x t * (1 - x t) - e ∧
      ∀ j q, q ∈ Set.Ioc (0 : ℝ) 1 →
        q * x t ^ 2 * (1 - m j (t - log q / 2)) ≤
          m j (t - log q / 2) * (R j + q^2 * e) := by
  obtain ⟨e, R, k, he, hR, hk, he', hR'⟩ := budget_subsequence D hQ t
  have h := (hx t).comp hk
  refine ⟨e, R, he, hR, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto'
      (tendsto_finset_sum univ (fun j _ => (hR' j).const_mul (lam j)))
      ((h.mul (h.const_sub 1)).sub he') (fun n => (D (k n)).budget t)
  · intro j q hq
    have ha := (hm j (t - log q / 2)).comp hk
    exact le_of_tendsto_of_tendsto'
      (((h.pow 2).const_mul q).mul (ha.const_sub 1))
      (ha.mul ((hR' j).add (he'.const_mul (q^2)))) (fun n => (D (k n)).test t j q hq)

theorem limit_data (hQ : ∀ n j t, (D n).Q j t ≤ 1)
    {a : ℝ} {b : J → ℝ} (Y : Profile a) (Z : ∀ j, Profile (b j))
    (hy : ∀ t, Tendsto (fun n => (D n).full.M t) atTop (𝓝 (Y.M t)))
    (hz : ∀ j t, Tendsto (fun n => ((D n).part j).M t) atTop (𝓝 ((Z j).M t))) :
    ∃ d : RealData lam a b, d.full = Y ∧ d.part = Z := by
  choose e R he hR hbud htest using budget_limit D hQ Y.M (fun j => (Z j).M) hy hz
  exact ⟨{
    full := Y
    part := Z
    weight := (D 0).weight
    projection := fun t j => le_of_tendsto_of_tendsto' (hy t) (hz j t)
      (fun n => (D n).projection t j)
    η := e
    Q := fun j t => R t j
    eta_nonneg := he
    Q_nonneg := fun j t => hR t j
    budget := hbud
    test := htest
  }, rfl, rfl⟩

end Budget

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}

theorem projectedVar_bound (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (s : Finset I) (Y : (∀ i, Ω i) → ℝ) (t : ℝ) :
    projectedVar w s (sample (weight w) Y t) ≤ 1 := by
  have hw' := weight_pos hw
  have hs' := weight_sum hs
  have h := projectedVar_packing hw hs (fun _ : Unit => s) (fun _ => 1)
    (fun _ => zero_le_one) (fun i => by by_cases hi : i ∈ s <;> simp [hi]) (sample_memLp _ Y hw' hs' t)
  rw [energy_sample] at h
  simpa using h.trans ((sub_le_self _ (norm2_nonneg _)).trans (fisher_le_one _ Y hw' hs' t))

end EntropyIncrements.Gauss
