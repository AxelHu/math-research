module

public import PricePolar.Quadratic

/-! Normal forms for phases with vanishing joint polarization modulo local readings. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d : ℕ}


variable {L : ι → G →+ H} {f : G → A}
variable [Nonempty ι]

def Reconstruct (L : ι → G →+ H) : Prop :=
  ∃ r : ι → H →+ G, ∀ x : G, ∑ i, r i (L i x) = x

omit [Nonempty ι] in
theorem local_additive (h : Reconstruct L) (b : G →+ A) : Local L b := by
  obtain ⟨r,hr⟩ := h
  exact ⟨fun i y => b (r i y),fun x => by rw [← map_sum,hr]⟩

theorem local_linear (h : Reconstruct L) (hf : DegreeLT 2 f) : Local L f := by
  obtain ⟨b,hb⟩ := additive_of_degree hf
  rw [show f = (⇑b + fun _ => f 0) from funext hb]
  exact (local_additive h b).add (Local.const _)

theorem quadratic_form (h : Reconstruct L) (hf : DegreeLT 3 f) :
    ∃ B : G →+ G →+ A, Local L (f - diag B) := by
  classical
  obtain ⟨r,hr⟩ := h
  let u := fun i => (r i).comp (L i)
  have hp (s : Finset ι) :
      ∃ B : G →+ G →+ A, Local L (fun x => f ((∑ i ∈ s, u i) x) - diag B x) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,?_⟩
      simpa [diag] using (Local.const (L := L) (f 0))
    | insert i s hi ih =>
      obtain ⟨B,hB⟩ := ih
      let v := ∑ j ∈ s, u j
      refine ⟨B + pairAlong (polarForm hf) (u i) v, ?_⟩
      have ha : Local L (fun x => f (u i x)) :=
        Local.single i (fun y => f (r i y))
      convert (ha.add hB).sub (Local.const (f 0)) using 1
      funext x
      rw [Finset.sum_insert hi]
      change f (u i x + v x) - (B x x + polarForm hf (u i x) (v x)) =
        f (u i x) + (f (v x) - B x x) - f 0
      rw [polarForm_apply]
      abel
  obtain ⟨B,hB⟩ := hp Finset.univ
  refine ⟨B,?_⟩
  convert hB using 1
  funext x
  have hh : (∑ i, u i) x = x := by
    have hs (s : Finset ι) : (∑ i ∈ s, u i) x = ∑ i ∈ s, r i (L i x) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,AddMonoidHom.add_apply,ih]
        rfl
    exact (hs _).trans (hr x)
  rw [hh]
  rfl

end PhasePrices.Polar
