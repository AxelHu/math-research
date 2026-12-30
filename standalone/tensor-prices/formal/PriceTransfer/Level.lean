module
public import PriceTransfer.Action

@[expose] public section

/-!
# Canonical single-level estimate

No choices of affine slice parametrizations are required. The
deficit loss is charged to twice the number of bits carried by the
information set of the quotient. A prime-field vector letter of
dimension d therefore costs O(d log p) per information coordinate.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators
variable {W R T G : Type*} [AddCommGroup W] [Fintype W] [DecidableEq (Dual W)]
    [AddCommGroup R] [Fintype R] [AddCommGroup T] [Fintype T]
    [AddCommGroup G] [Fintype G] [DecidableEq G] {I : Type} [LinearOrder I] [Fintype I]
    {p : Dual ((I → W) × R) → G} {q : Dual ((I → W) × T) → G}

omit [Fintype G] in
lemma Code.kernel_size (C : Code p q) {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d) :
    (univ.filter (fun w => C.π w = 0)).card ≤ 2 ^ (d * C.A.card) := by
  let S := univ.filter (fun w => C.π w = 0)
  let f (x : S) (i : ↥C.A) := x.val i
  have he : Function.Injective f := by
    intro x y hh
    exact Subtype.ext (C.infoA 0 _ x.property _ y.property fun i hi => congrFun hh ⟨i, hi⟩)
  have hf := Fintype.card_le_of_injective f he
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
    show Fintype.card (Dual W) = Fintype.card W from AddChar.card_eq] at hf
  rw [pow_mul]
  exact hf.trans (Nat.pow_le_pow_left hd _)

lemma Code.relations (C : Code p q) {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d)
    {s : I → Bool} {L : MaskSpace C.π s →+ (I → W) × R} (h : Acts C.π s L) :
    ∃ K : Finset (↥(active s) → Dual W),
      (∀ x, x ∈ K ↔ combine (move L) x = 0) ∧ K.card ≤ 2 ^ (d * C.A.card) := by
  classical
  let _ : DecidableEq (↥(active s)) := LinearOrder.toDecidableEq
  let S := univ.filter (fun w => C.π w = 0)
  let K := univ.filter (fun x => combine (move L) x = 0)
  have hs : K ⊆ S.image (fun w (i : ↥(active s)) => w i) := by
    intro x hx
    obtain ⟨z,hz,he⟩ := h.restrict x (mem_filter.mp hx).2
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩, he⟩
  exact ⟨K, fun x => by simp [K],
    (card_le_card hs).trans (card_image_le.trans (C.kernel_size hd))⟩

omit [DecidableEq (Dual W)] in
lemma Close.shifted_peak (a b : W → ℂ) {ε : ℝ}
    (ha : Close a ε) (hb : Close b ε) (he : 2 * (2 * ε) ≤ 1)
    (u v : W) (ψ : Dual W) :
    ‖fourier (fun z => a (u + z) * b (v + z)) ψ‖ ^ 2 ≤ Real.exp (-deficit a b) := by
  have hx (z : W) : a (u + z) * b (v + z) = shifted a b (v - u) (u + z) := by
    unfold shifted
    rw [show u + z + (v - u) = v + z by abel]
  have hn (z : W) : ‖a (u + z) * b (v + z) - 1‖ ≤ 2 * ε := by
    rw [hx]
    exact (ha.mul hb _).near _
  have hm : (𝔼 z, a (u + z) * b (v + z)) = 𝔼 z, shifted a b (v - u) z :=
    Fintype.expect_equiv (Equiv.addLeft u) _ _ hx
  refine (pow_le_pow_left₀ (norm_nonneg _) (near_one_peak _ hn he ψ) 2).trans ?_
  rw [hm]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [deficit, neg_sub, sub_add_cancel]
  exact le_sup' (fun w => ‖𝔼 z, shifted a b w z‖ ^ 2) (mem_univ _)

def slotValue (a b : I → W → ℂ) (r : R → ℂ) (t : T → ℂ)
    (x : (I → W) × R) (y : (I → W) × T) : ℂ :=
  punctured a r x * punctured b t y

variable {C : Code p q} {s : I → Bool}
    {L : MaskSpace C.π s →+ (I → W) × R} {M : MaskSpace C.π s →+ (I → W) × T}

omit [Fintype G] in
lemma active_split (hl : Acts C.π s L) (hm : Acts C.π s M)
    (a b : I → W → ℂ) (r : R → ℂ) (t : T → ℂ)
    (hr : ∀ z, ‖r z‖ ≤ 1) (ht : ∀ z, ‖t z‖ ≤ 1)
    {ε : ℝ} (ha : ∀ i, Close (a i) ε) (hb : ∀ i, Close (b i) ε)
    (x : (I → W) × R) (y : (I → W) × T) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ z, slotValue a b r t (x + L z) (y + M z) =
      c * ∏ i : ↥(active s), a i (x.1 i + move L i z) * b i (y.1 i + move L i z) := by
  let f i := a i (x.1 i) * b i (y.1 i)
  refine ⟨((∏ i ∈ (active s)ᶜ, f i) * r x.2) * t y.2, ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_prod]
    have hf i : ‖f i‖ = 1 := by simp [f, (ha i).unit, (hb i).unit]
    simp only [hf, prod_const_one, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hr _)).trans (ht _)
  intro z
  let F i := a i (x.1 i + (L z).1 i) * b i (y.1 i + (L z).1 i)
  have hs : (∏ i, F i) = (∏ i : ↥(active s), F i) * ∏ i ∈ (active s)ᶜ, f i := by
    rw [← prod_mul_prod_compl (active s) F]
    exact congrArg₂ (· * ·) ((active s).prod_attach F).symm
      (prod_congr rfl fun i hi => by simp [F, f, hl.fixed i (mem_compl.mp hi)])
  unfold F at hs
  rw [prod_mul_distrib] at hs
  simp only [slotValue, punctured, many, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    hl.residual, hm.residual, add_zero, ← hl.equal hm]
  change _ = _ * ∏ i : ↥(active s), F i
  rw [mul_mul_mul_comm, hs]
  ring

theorem canonical_fibre [Fintype (MaskSpace C.π s)]
    (hl : Acts C.π s L) (hm : Acts C.π s M)
    (a b : I → W → ℂ) (r : R → ℂ) (t : T → ℂ)
    (hr : ∀ z, ‖r z‖ ≤ 1) (ht : ∀ z, ‖t z‖ ≤ 1)
    {ε : ℝ} (ha : ∀ i, Close (a i) ε) (hb : ∀ i, Close (b i) ε)
    (he : 2 * (2 * ε) ≤ 1) {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d)
    (x : (I → W) × R) (y : (I → W) × T) :
    ‖𝔼 z, slotValue a b r t (x + L z) (y + M z)‖ ^ 2 ≤
      Real.exp (2 * ((d * C.A.card : ℕ) : ℝ) * (2 * ε) ^ 2) *
      penalty (fun i => deficit (a i) (b i)) s := by
  let _ : DecidableEq (↥(active s)) := LinearOrder.toDecidableEq
  obtain ⟨c,hc,hz⟩ := active_split hl hm a b r t hr ht ha hb x y
  simp_rw [hz, ← mul_expect, norm_mul]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc) 2).trans ?_
  obtain ⟨K,hK,hcard⟩ := C.relations hd hl
  let f (i : ↥(active s)) (v : W) := a i (x.1 i + v) * b i (y.1 i + v)
  have hf (i) (v) : ‖f i v‖ ≤ 1 := by simp [f, (ha i).unit, (hb i).unit]
  rw [penalty_eq, ← Real.exp_add, ← (univ.filter (fun i => s i = false)).sum_attach (fun i => deficit (a i) (b i))]
  exact relation_slice (move L) f hf K hK hcard
    (fun i => deficit (a i) (b i)) ((2 * ε) ^ 2) (sq_nonneg _)
    (fun i => (deficit_bounds (ha i) (hb i)).2.2)
    (fun i => Close.shifted_peak _ _ (ha i) (hb i) he (x.1 i) (y.1 i))

end
end PhasePrices.Transfer
