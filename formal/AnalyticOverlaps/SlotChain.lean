import AnalyticOverlaps.SlotPacket

/-! Two separate inequalities of the information chain. The pointwise
decoder in SlotPrefix already proves their combined bound. Here we
also identify the intermediate posterior entropies explicitly. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {X A C Y O Z G : Type*}
variable [Fintype X] [Fintype A] {p : A → ℝ} {w : X → ℝ}

omit [Fintype A] in
lemma surprise_refine (w : X → ℝ) (a : X → A) (b : A → Y) (f : X → O) (x : X) :
    surprise w a f x - surprise w (b ∘ a) f x =
      surprise w a (fun y => (f y, b (a y))) x := by
  have hm : mass w (fun y => ((f y, b (a y)), a y)) x =
      mass w (fun y => (f y, a y)) x := by
    apply mass_congr
    intro y
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, congrArg b h.2⟩, h.2⟩⟩
  simp only [surprise, Function.comp_apply, hm]
  ring

lemma refinement_step (hp : ∀ a, 0 < p a) (hw : ∀ x, 0 < w x)
    (a : X → A) (b : A → Y) (c : A → C) (f : X → O)
    (hc : ∀ x y, f y = f x → c (a y) = c (a x)) :
    ∑ x, w x * (surprise w a f x - surprise w (b ∘ a) f x +
      (log (p (a x)) - log (mass p (fun i => (c i, b i)) (a x)))) ≤ 0 := by
  let g := fun x => (f x, b (a x))
  let M : ℝ := Fintype.card A + 1
  have hM : 0 < M := by unfold M; positivity
  have hcard : (Fintype.card A : ℝ) ≤ M := by unfold M; linarith
  have hcg (x y : X) (hy : g y = g x) : c (a y) = c (a x) :=
    hc x y (congrArg Prod.fst hy)
  have hf (x : X) : ¬Ambiguous (b ∘ a) g x := by
    rintro ⟨y, hy, hne⟩
    have h := congrArg Prod.snd hy
    exact hne h
  have h := decoder_log hw (decoder_code hp a b c g hcg hM hcard)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro x _
  rw [surprise_refine, code, if_neg (hf x), div_one,
      log_div (hp (a x)).ne' (mass_pos hp _ _).ne']

variable [Fintype G] {q : G → ℝ} {k : ℕ}

lemma prior_slot_mean (hp1 : ∑ a, p a = 1) (hq1 : ∑ g, q g = 1)
    (i : Fin k) (b : A → Y) (c : A → C) :
    ∑ x, law p q k x * surprise p b c (x.1 i) = ∑ a, p a * surprise p b c a := by
  rw [Fintype.sum_prod_type]
  simp only [law, ← sum_mul, ← mul_sum, hq1, mul_one]
  exact wordLaw_marginal hp1 i (surprise p b c)

lemma chain_gain_nats (hp : ∀ a, 0 < p a) (hq : ∀ g, 0 < q g)
    (b : A → Y) (c : A → C) (z : Sample A G k → Z) :
    ∑ i : Fin k, ∑ x, law p q k x * (surprise p b c (x.1 i) -
      surprise (law p q k) (b ∘ target i) (view c z i.val) x) ≤
    ∑ x, law p q k x * surprise (law p q k) z (report c) x := by
  let w := law p q k
  let f := fun (i : Fin k) x =>
    surprise w (target i) (view c z i.val) x -
    surprise w (b ∘ target i) (view c z i.val) x +
      (log (p (x.1 i)) - log (mass p (fun a => (c a, b a)) (x.1 i)))
  have hstep (i : Fin k) : ∑ x, w x * f i x ≤ 0 :=
    refinement_step hp (law_pos hp hq k) (target i) b c (view c z i.val) (view_coarse c z i)
  have hsum (x : Sample A G k) :
      (∑ i : Fin k, (surprise p b c (x.1 i) -
        surprise w (b ∘ target i) (view c z i.val) x)) -
      surprise w z (report c) x = ∑ i, f i x := by
    have ht := log_prior hp hq c x
    rw [sum_sub_distrib] at ht
    simp only [f, sum_add_distrib, sum_sub_distrib, view_chain]
    simp only [surprise, sum_sub_distrib, w]
    linarith only [ht]
  rw [sum_comm, ← sub_nonpos, ← sum_sub_distrib]
  change (∑ x, ((∑ i, w x * (surprise p b c (x.1 i) -
    surprise w (b ∘ target i) (view c z i.val) x)) - w x * surprise w z (report c) x)) ≤ 0
  simp_rw [← mul_sum, ← mul_sub, hsum, mul_sum]
  rw [sum_comm]
  exact sum_nonpos (fun i _ => hstep i)

/-- The chain rule with exact true prefixes, before bounding any
posterior entropy by the probability of an error. -/
theorem row_chain (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (b : A → Y) (c : A → C) (z : Sample A G k → Z) :
    k * entropy p b c -
      (∑ i : Fin k, entropy (law p q k) (b ∘ target i) (view c z i.val)) ≤
      entropy (law p q k) z (report c) := by
  have h := chain_gain_nats hp hq b c z
  simp only [mul_sub, sum_sub_distrib, prior_slot_mean hp1 hq1,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [entropy, div_eq_mul_inv, ← sum_mul, ← mul_assoc, ← sub_mul]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (log_nonneg (by norm_num)))

end AnalyticOverlaps.Slot
