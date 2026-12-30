module
public import PriceParity.Rotate

@[expose] public section

/-!
# Doubling a quadratic pairing in odd characteristic
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I Y}

theorem double_pairing [Finite X] [FiniteDimensional K X] (hd : ScalarDetection L)
    (ho : (2 : K) ≠ 0) (hf : Quadratic L f)
    (e : X ≃ₗ[K] Y) (d : Y ≃ₗ[K] X) (h : Transfer L f g e.toLinearMap d.toLinearMap) :
    AffineEq L (together f f) (together g g) := by
  let T := d.toLinearMap.comp e.toLinearMap
  have ht : IsUnit T := (End.isUnit_iff _).mpr (d.bijective.comp e.bijective)
  have he : Transfer L f f T T := h.comp h.symm
  have : Finite (End K X) := end_finite
  obtain ⟨a,b,ha,hb,hc⟩ := generated_squares (two_end_unit ho) ht
  have hab := generated_commute ha hb
  let R := LinearEquiv.ofBijective (rotate a b)
    (rotate_bijective hab (by rw [hc]; exact ht))
  apply compare_forms hd R (e.prodCongr e)
  intro W _ _ x y
  have hr := polar_rotation hf (hf.generated he ha) (hf.generated he hb) hab x y
  rw [hc] at hr
  refine hr.trans ?_
  rw [polar_together]
  exact congrArg₂ (·+·) (h.act (fst x) (post e.toLinearMap (fst y))).symm
    (h.act (snd x) (post e.toLinearMap (snd y))).symm

theorem SamePairing.double {a b : Code K I} (h : SamePairing L a b)
    (hd : ScalarDetection L) (ho : (2 : K) ≠ 0) (ha : Quadratic L a.phase) :
    2 • code L a = 2 • code L b := by
  obtain ⟨e,d,he⟩ := h
  rw [two_nsmul,two_nsmul,code_sum,code_sum,code_eq]
  exact double_pairing hd ho ha e d he

lemma nonlinear_totals {x y : States L} (hd : ScalarDetection L) (ho : (2 : K) ≠ 0)
    {p : Presentation x} {q : Presentation y} {m : ℕ} (hm : 0 < m)
    (h : PowerMatch m p q) :
    (∑ i, code L (p.part i)) = ∑ j, code L (q.part j) := by
  obtain ⟨r,hr⟩ := remove_copies hm (fun i => code L (p.part i))
    (fun j => code L (q.part j)) h.copies
    (fun i => (h.matched i).odd hd ho (p.atom i.2))
  exact Fintype.sum_equiv r _ _ hr

theorem odd_char_double (hd : ScalarDetection L) (ho : (2 : K) ≠ 0) :
    DoubleLaw (States L) := by
  intro m hm x y he
  obtain ⟨p,q,⟨h⟩⟩ := matching_law L m hm x y he
  have hq := h.quadratic.double hd ho p.hq
  have hr := nonlinear_totals hd ho hm h
  conv_lhs => rw [p.total,smul_add,hq,hr,← smul_add,← q.total]

end
end PhasePrices.Parity
