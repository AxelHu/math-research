import CutOverlaps.Ledger

/-! The total discarded and ambiguous charge. The two exceptional
events contribute at most four times the square root of their
probability budget, independent of the number of refinements. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A ι : Type*} [MeasurableSpace A] (p : Process A)
    {n s : ℕ} {U W G : Set (Path A)} {a L : ℝ}
    {t : Finset ι} {r : ι → Level A} {u : ι → Path A → ℝ}

theorem total_loss (ha : 0 < a) (hL : 0 ≤ L)
    (hU : MeasurableSet U) (hW : MeasurableSet W) (hG : MeasurableSet G)
    (smallU : p.law.real U ≤ a^2) (smallW : p.law.real W ≤ a^2)
    (cover : ∀ i ∈ t, (r i).covered n s U W)
    {d : ι → ℝ} (hd : ∀ i ∈ t, 0 ≤ d i)
    (small : ∀ i ∈ t, (r i).small p s G (d i))
    {V : Path A → ℝ} (tail : Integrable (spill V L) p.law)
    (hu : ∀ i ∈ t, Integrable (u i) p.law)
    (pos : ∀ x, ∀ i ∈ t, 0 ≤ u i x)
    (total : ∀ x, ∑ i ∈ t, u i x ≤ V x) :
    (∑ i ∈ t, (r i).loss p s (u i)) ≤
      L * ((4*a + p.law.real Gᶜ) + ∑ i ∈ t, d i) +
        2 * ∫ x, spill V L x ∂p.law := by
  have left : ∀ i ∈ t, Integrable (fun x => (r i).weight s x * u i x) p.law :=
    fun i hi => cost_integrable p s (r i).md (r i).me (hu i hi)
  have e : ∀ i ∈ t, Integrable ((r i).extra s G) p.law :=
    fun i _ => (r i).extra_integrable p s hG
  have c := common_integrable p n s hU hW a
  have g := bit_integrable p.law hG.compl
  have extra := integrable_finset_sum t e
  have cg : Integrable (fun x => common n s U W a x + bit Gᶜ x) p.law := c.add g
  have base : Integrable (fun x => L * ((common n s U W a x + bit Gᶜ x) +
      ∑ i ∈ t, (r i).extra s G x)) p.law := (cg.add extra).const_mul L
  have upper := tail.const_mul 2
  have good := common_mean p n s hU hW ha smallU smallW
  have err : (∑ i ∈ t, ∫ x, (r i).extra s G x ∂p.law) ≤ ∑ i ∈ t, d i :=
    Finset.sum_le_sum fun i hi => (r i).extra_mean p hG (hd i hi) (small i hi)
  calc
    _ = ∑ i ∈ t, ∫ x, (r i).weight s x * u i x ∂p.law :=
      Finset.sum_congr rfl fun i hi => (r i).centered_loss p s (hu i hi)
    _ = ∫ x, ∑ i ∈ t, (r i).weight s x * u i x ∂p.law :=
      (integral_finset_sum t left).symm
    _ ≤ ∫ x, L * ((common n s U W a x + bit Gᶜ x) +
          ∑ i ∈ t, (r i).extra s G x) + 2 * spill V L x ∂p.law :=
      integral_mono (integrable_finset_sum t left) (base.add upper)
        (fun x => ledger_point ha hL cover G x (pos x) (total x))
    _ ≤ _ := by
      rw [integral_add base upper,integral_const_mul,integral_const_mul,
        integral_add cg extra,integral_add c g,
        bit_mean p.law hG.compl,integral_finset_sum t e]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add good le_rfl) err) hL) le_rfl

end CutOverlaps
