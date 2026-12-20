import AnalyticOverlaps.SlotChain

/-! The posterior at a single slot costs at most its ambiguity
probability times the logarithm of the alphabet size. We allow the
labels to have values in an infinite space. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {X A C Y O Z G : Type*} {k : ℕ}
variable [Fintype X] [Fintype A] {w : X → ℝ} {M : ℝ}

/-- The conditional code is uniform on ambiguous cells and deterministic
on every other cell. The bound also works for unnormalised weights. -/
lemma uncertainty_nats (hw : ∀ x, 0 < w x) (a : X → A) (f : X → O)
    (hM : 0 < M) (hcard : (Fintype.card A : ℝ) ≤ M) :
    (∑ x, w x * surprise w a f x) ≤
    ∑ x, w x * (hit (Ambiguous a f x) * log M) := by
  let d := fun x => if Ambiguous a f x then 1/M else 1
  have hd : Decoder a f d := by
    constructor
    · intro x
      unfold d
      split <;> positivity
    intro x
    by_cases he : Ambiguous a f x
    · refine ⟨fun _ => 1 / M, fun _ => by positivity, ?_, ?_⟩
      · simpa [sum_const, nsmul_eq_mul, ← mul_div_assoc] using
          (div_le_one hM).mpr hcard
      intro y hy
      simp only [d, if_pos (he.transfer hy), le_refl]
    refine ⟨fun i => if i = a x then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split <;> simp
    · simp
    intro y hy
    have ha : a y = a x := by_contra fun h => he ⟨y,hy,h⟩
    have hf : ¬ Ambiguous a f y := fun h => he (h.transfer hy.symm)
    simp only [d, if_neg hf, if_pos ha, le_refl]
  have hl (x : X) : log (d x) = -(hit (Ambiguous a f x) * log M) := by
    by_cases h : Ambiguous a f x <;> simp [d, hit, h]
  have h := decoder_log hw hd
  simp only [hl, ← sub_eq_add_neg, mul_sub, sum_sub_distrib] at h
  exact sub_nonpos.mp h

lemma projected_uncertainty (hw : ∀ x, 0 < w x) (a : X → A)
    (b : A → Y) (f : X → O) (hM : 0 < M) (hcard : (Fintype.card A : ℝ) ≤ M) :
    (∑ x, w x * surprise w (b ∘ a) f x) ≤
    ∑ x, w x * (hit (Ambiguous (b ∘ a) f x) * log M) := by
  let enc : X → ↥(univ.image b) :=
    fun x => ⟨b (a x), mem_image.mpr ⟨a x, mem_univ _, rfl⟩⟩
  have hn : (Fintype.card ↥(univ.image b) : ℝ) ≤ M := by
    apply le_trans _ hcard
    have h : (univ.image b).card ≤ Fintype.card A := by
      simpa only [card_univ] using card_image_le (s := univ) (f := b)
    rw [Fintype.card_coe]
    exact_mod_cast h
  have he (x y : X) : enc y = enc x ↔ b (a y) = b (a x) := Subtype.ext_iff
  have hs (x : X) : surprise w enc f x = surprise w (b ∘ a) f x := by
    unfold surprise
    congr 2
    apply mass_congr
    intro y
    simp only [Prod.mk.injEq, he, Function.comp_apply]
  have ha (x : X) : Ambiguous enc f x ↔ Ambiguous (b ∘ a) f x := by
    simp only [Ambiguous, Ne, he, Function.comp_apply]
  simpa only [hs, ha] using uncertainty_nats hw enc f hM hn

variable [Fintype G] {p : A → ℝ} {q : G → ℝ} {μ₀ d ε : ℝ}
variable {b : A → Y} {c : A → C} {z : Sample A G k → Z}

/-- Conditioning on the exact past is literal. The conclusion bounds
the entropy of the current refined label itself, not an entropy of errors. -/
theorem slot_posterior (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hmin : ∀ a, μ₀ ≤ p a) (hμ : 0 < μ₀)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hcard : (Fintype.card A : ℝ) ≤ M)
    (hd : log M ≤ d) (he : ∀ r i, prob q (Collision c b z r i) ≤ ε)
    (i : Fin k) :
    entropy (law p q k) (b ∘ target i) (view c z i.val) ≤
      d * ε / μ₀ * entropy p b c := by
  have hc := slot_credit hp hp1 hmin hμ hq hq1 hε hM hd he i
  simp only [credit, mul_sub, sum_sub_distrib, prior_slot_mean hp1 hq1] at hc
  have hu := projected_uncertainty (law_pos hp hq k) (target i) b (view c z i.val)
    (zero_lt_one.trans_le hM) hcard
  have hamb (x : Sample A G k) :
      Ambiguous (b ∘ target i) (view c z i.val) x ↔ Collision c b z x.1 i x.2 :=
    collision_iff c b z i x.1 x.2
  simp only [hamb] at hu
  rw [entropy, entropy, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  linarith only [hu,hc]

theorem posterior_of_first_return {n : ℕ} {T : Returns A G k}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hμ : 0 < μ₀) (hμ1 : μ₀ ≤ 1)
    (hd : 2 * bitLog M + bitLog (1/μ₀) + 4 ≤ d)
    (hcard : (Fintype.card A : ℝ) ≤ M^n)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hmin : ∀ a, μ₀^n ≤ p a)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (he : Endpoints T b c z) (hf : FirstBound T q c (returnCost d n)) (i : Fin k) :
    entropy (law p q k) (b ∘ target i) (view c z i.val) ≤
      relativeLoss M n * entropy p b c := by
  have hprice : log (M^n) ≤ n * bitLog M := by
    rw [log_pow]
    exact mul_le_mul_of_nonneg_left (log_le_bitLog hM) (Nat.cast_nonneg _)
  have h := slot_posterior hp hp1 hmin (pow_pos hμ n) hq hq1
    (pow_nonneg (by positivity : 0 ≤ μ₀/4) n) (one_le_pow₀ hM) hcard hprice
    (collision_small hn hM hμ hμ1 hd hcard hq he hf) i
  have heq : n * bitLog M * (μ₀/4)^n / μ₀^n = relativeLoss M n := by
    rw [relativeLoss, div_pow]
    field_simp
  rwa [heq] at h

/-- A second proof of the row lower bound, by summing separately
estimated posterior entropies. -/
theorem combine_posteriors {δ : ℝ}
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (he : ∀ i : Fin k, entropy (law p q k) (b ∘ target i) (view c z i.val) ≤
      δ * entropy p b c) :
    (1 - δ) * k * entropy p b c ≤ entropy (law p q k) z (report c) := by
  have h := sum_le_sum fun i (_ : i ∈ univ) => he i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact le_trans (by linarith only [h]) (row_chain hp hp1 hq hq1 b c z)

variable {Λ : Type*} [Fintype Λ] [Nonempty Λ] {n K : ℕ}
variable {u : Λ → ℝ} {γ : ℝ} {b' : Row Λ n → Y} {c' : Row Λ n → C}
    {z' : Packet Λ n K k → Z} {T' : LocalTest (Row Λ n) (Row Λ (K*n))}

theorem packet_posterior (hu : ∀ a, 0 < u a) (hu1 : ∑ a, u a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass u) + 4 ≤ γ * K)
    (he : LocalEndpoints T' b' c' z')
    (hf : LocalBound T' (wordLaw u (K*n)) c' (returnCost (γ*K) n) k)
    (i : Fin k) :
    entropy (packetLaw u n K k) (b' ∘ target i) (view c' z' i.val) ≤
      relativeLoss (Fintype.card Λ) n * entropy (wordLaw u n) b' c' := by
  have hμ := leastMass_pos hu
  have hq := wordLaw_pos hu (K*n)
  have hq1 := wordLaw_total hu1 (K*n)
  exact posterior_of_first_return hn (alphabet_one Λ) hμ (leastMass_le_one hu hu1)
    hrate (by simp [Row]) (wordLaw_pos hu n) (wordLaw_total hu1 n)
    (wordLaw_min hμ.le (leastMass_le u) n) (wordLaw_pos hq (k-1))
    (wordLaw_total hq1 (k-1)) he.lift (hf.lift hq hq1) i

theorem packet_entropy_chain (hu : ∀ a, 0 < u a) (hu1 : ∑ a, u a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass u) + 4 ≤ γ * K)
    (he : LocalEndpoints T' b' c' z')
    (hf : LocalBound T' (wordLaw u (K*n)) c' (returnCost (γ*K) n) k) :
    (1 - relativeLoss (Fintype.card Λ) n) * k * entropy (wordLaw u n) b' c' ≤
      entropy (packetLaw u n K k) z' (report c') :=
  combine_posteriors (wordLaw_pos hu n) (wordLaw_total hu1 n)
    (wordLaw_pos (wordLaw_pos hu (K*n)) (k-1))
    (wordLaw_total (wordLaw_total hu1 (K*n)) (k-1))
    (packet_posterior hu hu1 hn hrate he hf)

end AnalyticOverlaps.Slot
