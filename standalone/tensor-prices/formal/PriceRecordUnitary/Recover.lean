module

public import PriceRecordUnitary.Isolate

/-! Recover the support permutations and the actual circle-valued
phases of all the nonzero coefficients. No finiteness assumption
on a scalar field, or any polynomial assumption, is involved. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

variable {J A B C D : Type*} [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {R : A → A → J → C} {S : B → B → J → D}
  {f : A → A → UnitAddCircle} {g : B → B → UnitAddCircle}
  {U V : Gate A B} {M N : J → Gate C D}

def Follows (U : Gate A B) (u : A ≃ B) : Prop :=
  ∀ x z, U.M z x ≠ 0 ↔ u x = z

theorem Follows.phases {u : A ≃ B} (hu : Follows U u) :
    ∃ a : A → UnitAddCircle, ∀ x, wave (a x) = U.M (u x) x := by
  choose a ha using fun x => U.single_column (a := x) (b := u x)
    (fun z hz => ((hu x z).mp hz).symm)
  exact ⟨a,ha⟩

omit [Fintype J] in
theorem Paired.phases {e : J → C ≃ D} (he : Paired M N e) :
    ∃ t : J → C → UnitAddCircle, ∀ j c,
      wave (t j c) = (M j).M (e j c) c * (N j).M (e j c) c := by
  choose a ha using fun j => Follows.phases (U := M j) (u := e j) (he j).1
  choose b hb using fun j => Follows.phases (U := N j) (u := e j) (he j).2
  exact ⟨fun j c => a j c + b j c,fun j c => by rw [wave_add,ha,hb]⟩

/-- Independent nonzero entries of the whole-word gates cannot send a
fixed pair to two different pairs if the target records separate. -/
theorem Maps.words (h : Maps R S f g U V M N) {e : J → C ≃ D}
    (he : Paired M N e) (hr : Separates R) (hs : Separates S) :
    (∃ u : A ≃ B, Follows U u) ∧ (∃ v : A ≃ B, Follows V v) := by
  constructor
  · have hu (x : A) (z w : B) (hz : U.M z x ≠ 0) (hw : U.M w x ≠ 0) : z = w := by
      obtain ⟨d,hd⟩ := V.support.forward x
      exact (hs z d w d ((h.pointwise he hr hz hd).1.trans (h.pointwise he hr hw hd).1.symm)).1
    obtain ⟨u,hu,_⟩ := common_permutation U U hu
    exact ⟨u,hu⟩
  · have hv (x : A) (z w : B) (hz : V.M z x ≠ 0) (hw : V.M w x ≠ 0) : z = w := by
      obtain ⟨d,hd⟩ := U.support.forward x
      exact (hs d z d w ((h.pointwise he hr hd hz).1.trans (h.pointwise he hr hd hw).1.symm)).2
    obtain ⟨v,hv,_⟩ := common_permutation V V hv
    exact ⟨v,hv⟩

/-- Actual readout and phase constraints, with one independent local
phase at each whole word and each recorded letter. -/
def Witness (R : A → A → J → C) (S : B → B → J → D)
    (f : A → A → UnitAddCircle) (g : B → B → UnitAddCircle)
    (u v : A ≃ B) (e : J → C ≃ D) : Prop :=
  (∀ x y, S (u x) (v y) = permuted R e x y) ∧
    ∃ (a c : A → UnitAddCircle) (t : J → C → UnitAddCircle), ∀ x y,
      f x y - g (u x) (v y) = a x + c y + ∑ j, t j (R x y j)

theorem Maps.witness (h : Maps R S f g U V M N) (hr : Separates R)
    {u v : A ≃ B} {e : J → C ≃ D} (hu : Follows U u) (hv : Follows V v) (he : Paired M N e) :
    Witness R S f g u v e := by
  have hh (x y) := h.pointwise he hr ((hu x _).mpr rfl) ((hv y _).mpr rfl)
  obtain ⟨a,ha⟩ := hu.phases
  obtain ⟨c,hc⟩ := hv.phases
  obtain ⟨t,ht⟩ := he.phases
  refine ⟨fun x y => (hh x y).1,fun x => -a x,fun y => -c y,fun j r => -t j r,fun x y => ?_⟩
  have hp : a x + (f x y + ∑ j, t j (R x y j)) + c y = g (u x) (v y) := by
    apply wave_injective
    rw [wave_add,wave_add,wave_add,wave_sum,ha,hc]
    simp only [ht]
    exact (hh x y).2
  rw [← hp,sum_neg_distrib]
  exact (show ∀ r a c d : UnitAddCircle, r - (a + (r + d) + c) = -a + -c + -d
    from fun r a c d => by abel) (f x y) (a x) (c y) (∑ j, t j (R x y j))

theorem Maps.recover (h : Maps R S f g U V M N) (hr : Separates R) (hs : Separates S)
    (ho : ∀ j c, ∃ x y, R x y j = c) :
    ∃ (u v : A ≃ B) (e : J → C ≃ D), Follows U u ∧ Follows V v ∧
      Paired M N e ∧ Witness R S f g u v e := by
  obtain ⟨e,he⟩ := h.paired ho
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h.words he hr hs
  exact ⟨u,v,e,hu,hv,he,h.witness hr hu hv he⟩

end PhasePrices.RecordUnitary
