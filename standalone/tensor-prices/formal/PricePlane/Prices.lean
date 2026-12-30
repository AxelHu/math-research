module

public import PricePlane.Sound

/-!
# The price inequality under the operational interface

It suffices to interpret the single-step rules at an unbounded sequence
of powers of the given array. The per-addition bound may depend on all
the geometry and dimensions, but must be fixed on this sequence.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Filter Real Fintype

variable {I A : Type*} [DecidableEq I]

def Prices (G : Geometry I) (t : I → ℝ) (lam : ℝ) (Y : G.Single A)
    (T : Table I) (p : ℝ) : Prop :=
  ∃ merge : ℝ, ∃ᶠ n : ℕ in atTop, ∃ (F : Rules G n t lam merge) (P : View I),
    F.reads (G.tensorPower n Y) P ∧ (∀ x, P (mixed [] x) ≤ n*T x) ∧
    n*p ≤ P (fun _ => none)

variable [Fintype I] {G : Geometry I} {Y : G.Single A} {t : I → ℝ}
    {T : Table I} {p lam : ℝ}

theorem Prices.bound (hp : Prices G t lam Y T p) (hy : Y ≠ 0)
    (ht : ∀ i, t i ∈ Set.Icc 0 1) (hc : Caps G.cap T)
    (q : Law I) (hm : marginal q = t) (s : ℕ) :
    p ≤ q.mean T + (∑ i, G.cap i) / 2^(s+1) +
      ((s : ℝ)+1) * (lam * (∑ i, log (G.d i))) := by
  obtain ⟨merge,seq⟩ := hp
  by_contra! h
  let C := q.mean T + (∑ i, G.cap i) / 2^(s+1) +
    ((s : ℝ)+1) * (lam * (∑ i, log (G.d i)))
  have hd : 0 < p-C := sub_pos.mpr h
  obtain ⟨N,hN⟩ := exists_nat_gt (((s : ℝ)+1)*card I*merge/(p-C))
  obtain ⟨n,⟨F,P,hr,hb,hl⟩,hn⟩ := (seq.and_eventually (eventually_gt_atTop N)).exists
  have he := hl.trans (finite_price (Nat.zero_lt_of_lt hn) ht hc q hm s F hy hr hb)
  have hf := (div_lt_iff₀ hd).mp (hN.trans (by exact_mod_cast hn : (N : ℝ) < n))
  unfold C at hf
  linarith

/-- The precision threshold on R is uniform over all arrays, auxiliary
dimensions, active dimensions, laws and choices of interpretation. -/
theorem price_uniform {ε : ℝ} (he : 0 < ε) (K lam : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ G : Geometry I, (∀ i, G.l i ≤ K*R) →
      ∀ (Y : G.Single A) (T : Table I) (t : I → ℝ) (q : Law I) (p : ℝ),
      Y ≠ 0 → (∀ i, t i ∈ Set.Icc 0 1) → Caps G.cap T → marginal q = t →
      Prices G t lam Y T p → p ≤ q.mean T + ε*R*∑ i, log (G.d i) := by
  obtain ⟨s,hs⟩ := scale_choice he K lam
  filter_upwards [hs] with R hr
  intro G hl Y T t q p hy ht hc hm hp
  apply (hp.bound hy ht hc q hm s).trans
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have he := G.mass_bound lam hl (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) s
  rw [mul_zero,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right hr
    (Finset.sum_nonneg fun _ _ => log_natCast_nonneg _))

end PhasePrices.Plane
