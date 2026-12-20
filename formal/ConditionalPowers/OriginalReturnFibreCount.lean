import ConditionalPowers.OriginalReturnPlane
import ConditionalPowers.OriginalReturnMassProduct

/-! The plane cover bounds the multiplicity of a joint grid reading.
We choose a fixed larger separation constant, so no packing loss is
needed in the target. The constant disappears in the box exponent. -/

noncomputable section
open Set Real Metric Filter Topology
open scoped Classical NNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation EntropyFromLabels

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] {S : Sources F}

namespace Axes
variable (A : S.Axes)

def separation (L : ℝ≥0) := 2 * (L * A.scale + 1)

theorem fibre_count {K : Set F} {G : F → Y} {δ : ℝ} {L : ℝ≥0}
    (lip : LipschitzOnWith L G (cthickening δ K))
    (P : S.Test) {t B : ℝ} (small : A.scale * exp (-t) ≤ δ) (hb : 0 ≤ B)
    (cells : ∀ y : F, ∃ n : ℕ, ∃ z : Fin n → Y, (n : ℝ) ≤ B ∧
      ∀ w ∈ cthickening δ K, w-y ∈ P.plane → ∃ j, dist (G w) (z j) ≤ exp (-t))
    {m : ℕ} {x : Fin m → S.Product}
    (hx : ∀ b i, x b i ∈ carrier (S.arm i)) (hk : ∀ b, S.e (x b) ∈ K)
    (sep : ∀ b c, b ≠ c → A.separation L * exp (-t) < dist (G (S.e (x b))) (G (S.e (x c)))) :
    ∀ a, ((Finset.univ.filter fun b => A.reading t P (x b) = a).card : ℝ) ≤ B := by
  intro a
  let T := Finset.univ.filter fun b => A.reading t P (x b) = a
  change (T.card : ℝ) ≤ B
  rcases T.eq_empty_or_nonempty with e|⟨c,hc⟩
  · simpa [e] using hb
  obtain ⟨n,z,hn,cover⟩ := cells (S.e (x c))
  have close (b : T) : ∃ j, dist (G (S.e (x b))) (z j) ≤ (L*A.scale+1)*exp (-t) := by
    have eq := ((Finset.mem_filter.mp b.property).2).trans
      (Finset.mem_filter.mp hc).2.symm
    obtain ⟨w,hw,distw⟩ := A.translate (hx b) (hx c) eq
    have wk := mem_cthickening_of_dist_le w _ δ K (hk b)
      ((dist_comm _ _).trans_le (distw.trans small))
    have xk := mem_cthickening_of_dist_le _ _ δ K (hk b)
      ((dist_self _).trans_le ((dist_nonneg.trans distw).trans small))
    obtain ⟨j,hj⟩ := cover w wk hw
    refine ⟨j,(dist_triangle _ (G w) _).trans ?_⟩
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add ((lip.dist_le_mul _ xk _ wk).trans
      (mul_le_mul_of_nonneg_left distw L.coe_nonneg)) hj
  choose j hj using close
  have h : Function.Injective j := by
    intro a b eq
    apply Subtype.ext
    by_contra ne
    have le := dist_triangle_right (G (S.e (x a))) (G (S.e (x b))) (z (j b))
    have ha := hj a
    rw [eq] at ha
    have hs := sep a b ne
    unfold separation at hs
    linarith [hj b]
  have nle := Fintype.card_le_of_injective j h
  rw [Fintype.card_coe,Fintype.card_fin] at nle
  exact le_trans (by exact_mod_cast nle) hn

end Axes

end ConditionalPowers.OriginalReturnProducts.Sources
