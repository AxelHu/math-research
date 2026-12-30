module
public import PriceParity.Copies

@[expose] public section

/-!
# Realizing repeated matches with one common background

An edge is witnessed by a comparison of the full products with
a nonsingular pair of diagonal blocks. The quadratic comparison
only requires independent changes of variables in the two slots.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

theorem transfer_plane {f : Phase I X} {g : Phase I Y}
    (e : X ≃ₗ[K] Y) (d : Y ≃ₗ[K] X) (h : Transfer L f g e.toLinearMap d.toLinearMap) :
    AffineEq L (plane f) (plane g) := by
  refine ⟨e.prodCongr d.symm,0,?_⟩
  let w := identity (X := X × X) L
  have hh := h.act (fst w) (post d.symm.toLinearMap (snd w))
  have he : post d.toLinearMap (post d.symm.toLinearMap (snd w)) = snd w :=
    Subtype.ext (funext fun x => funext fun i => d.apply_symm_apply _)
  rw [he] at hh
  rw [← val_id,← val_id L (affine _ _ _),val_affine,
    show (fixed L 0 : Route L (X × X) (Y × Y)) = 0 from rfl,add_zero,
    plane_val,plane_val]
  exact hh.symm

def SamePairing (L : J → I → K) (a b : Code K I) : Prop :=
  ∃ (e : a.space ≃ₗ[K] b.space) (d : b.space ≃ₗ[K] a.space),
    Transfer L a.phase b.phase e.toLinearMap d.toLinearMap

theorem SamePairing.hyp_eq {a b : Code K I} (h : SamePairing L a b) :
    hyp L a = hyp L b := by
  obtain ⟨e,d,he⟩ := h
  exact (code_eq L _ _).mpr (transfer_plane e d he)

def MatchAt (x : States L) (a b : Code K I) : Prop :=
  ∃ (c d : Code K I) (e : (c.space × a.space) ≃ₗ[K] (d.space × b.space))
    (t : I → d.space × b.space),
    code L c + code L a = x ∧
    cls L (together c.phase a.phase) =
      cls L (affine (together d.phase b.phase) e.toLinearMap t) ∧
    Function.Bijective (mainBlock e) ∧ Function.Bijective (mainBlock e.symm)

variable {x y z : States L} {a b : Code K I} {m : ℕ}

structure PowerMatch (m : ℕ) (p : Presentation x) (q : Presentation y) where
  quadratic : SamePairing L p.quad q.quad
  copies : (Fin m × p.indices) ≃ (Fin m × q.indices)
  matched : ∀ i, MatchAt (m • x) (p.part i.2) (q.part (copies i).2)

def Matching (L : J → I → K) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (x y : States L), m • x = m • y →
    ∃ (p : Presentation x) (q : Presentation y), Nonempty (PowerMatch m p q)

variable [CharP K 2]

theorem MatchAt.in_background (hd : ScalarDetection L) (h : MatchAt x a b)
    (hu : Under x z) : 2 • code L a + z = 2 • code L b + z := by
  obtain ⟨c,d,e,t,hc,he,hp,hq⟩ := h
  have hr : code L c + code L a = code L d + code L b :=
    (code_eq L (c.sum a) (d.sum b)).mpr ⟨e,t,he⟩
  have hw : Under (code L d) z := by
    rw [← hc,hr] at hu
    exact (Under.left _ _).trans hu
  induction z using state_induction with
  | h v =>
    have hh := (match_admissible e he hp hq).change_context ((under_code L d v).mp hw)
    simp only [two_nsmul,code_sum,code_eq]
    exact hh.double hd

omit [CharP K 2] in
lemma Presentation.under (p : Presentation x) : Under (code L p.quad) x := by
  conv_rhs => rw [p.total]
  exact .left _ _

omit [CharP K 2] in
lemma Presentation.doubled (p : Presentation x) :
    2 • x = 2 • code L p.quad + ∑ i, 2 • code L (p.part i) := by
  conv_lhs => rw [p.total,smul_add,smul_sum]

theorem PowerMatch.realize {p : Presentation x} {q : Presentation y}
    (hd : ScalarDetection L) (h : PowerMatch m p q)
    (hm : 0 < m) (hy : Under y x) : 2 • x + x = 2 • y + x := by
  have hr := matched_context hm (fun i => 2 • code L (p.part i))
    (fun i => 2 • code L (q.part i)) h.copies
    (fun i => (h.matched i).in_background hd (.power m x))
  have hq : 2 • code L p.quad + x = 2 • code L q.quad + x := by
    rw [absorb_state hd p.hq p.under,absorb_state hd q.hq (q.under.trans hy),h.quadratic.hyp_eq]
  rw [p.doubled,q.doubled]
  exact add_context hq hr

theorem double_law (hd : ScalarDetection L) (hc : HyperCancel L) (hw : Matching L) :
    DoubleLaw (States L) := by
  intro m hm v w h
  obtain ⟨p,q,⟨hr⟩⟩ := hw m hm v w h
  have he := hr.realize hd hm (.of_power hm h.symm)
  rw [two_nsmul] at he ⊢
  exact cancel_context hd hc ((Under.of_power hm h).trans (.multiple (by decide : 0 < 2) _)) he


end
end PhasePrices.Parity
