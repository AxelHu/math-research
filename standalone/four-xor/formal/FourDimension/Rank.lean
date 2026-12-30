module

public import FourDimension.Independent
public import FourDimension.Frame

@[expose] public section

noncomputable section

namespace FourDimension

open FourGame FourReverse FourClasses


namespace Frame

variable {G E : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup G] [Finite G]
  {D : Diagonal G} {s : G × G → Angle} (A : Frame G E)

lemma joint_winner {S : Submodule ℂ E} [FiniteDimensional ℂ S]
    (i : I) (hs : A.Stable i S) (hw : ∃ v ∈ S, v ≠ 0 ∧ v ∈ A.solutions D s) :
    ∃ v ∈ S, v ≠ 0 ∧ v ∈ A.solutions D s ∧
      ∀ t, ∃ c : ℂ, A.comm i t v = c • v := by
  obtain ⟨u, hu, hn, hu'⟩ := hw
  let T := S ⊓ A.solutions D s
  let : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le (show T ≤ S from inf_le_left)
  obtain ⟨v, hv, h, he⟩ := joint_eigenline (A.comm i) (S := T) ⟨u, ⟨hu, hu'⟩, hn⟩
    (fun t _ ht => ⟨A.stable_comm i hs t ht.1, A.win_comm i t ht.2⟩)
    (fun t u _ ht => A.comm_win i t u ht.2)
  exact ⟨v, hv.1, h, hv.2, he⟩

/-- Each translated winning vector lies on a joint eigenline for all
question rows. Equality of the eigenvalues implies equality of the
corresponding commutator data on v. -/
lemma weights {v : E} (hv : v ≠ 0) (hw : v ∈ A.solutions D s) (i : I)
    (he : ∀ t, ∃ c : ℂ, A.comm i t v = c • v) :
    ∃ w : G → G × G → ℂ,
      (∀ x z, A.row D z (A.U i x v) = w x z • A.U i x v) ∧
      ∀ x u, w x = w u → (A.model hv hw).linked i x u := by
  choose c hc using he
  refine ⟨fun x z => cis (s z) * c (D.questions i z,x), ?_, ?_⟩
  · intro x z
    have h : A.row D z (A.U i x v) =
        A.U i x (cis (s z) • A.comm i (D.questions i z,x) v) :=
      (A.model hv hw).row_action (can_ask D) z i x
    rw [h, hc, map_smul, map_smul, mul_smul]
  intro x u h y
  obtain ⟨z, hz⟩ := Model.realizes (can_ask D) i y
  have hn : cis (s z) ≠ 0 := by
    intro h₀
    have e := cis_norm (s z)
    rw [h₀, norm_zero] at e
    exact zero_ne_one e
  have e : c (D.questions i z,x) = c (D.questions i z,u) :=
    mul_left_cancel₀ hn (congrFun h z)
  rw [hz] at e
  change A.comm i (y,x) v = A.comm i (y,u) v
  rw [hc, hc, e]

/-- The cardinality of the image of a compatible representative is
bounded by the dimension of any stable local subspace meeting the
winning subspace nontrivially. -/
theorem cost {S : Submodule ℂ E} [FiniteDimensional ℂ S]
    (i : I) (hs : A.Stable i S) (hw : ∃ v ∈ S, v ≠ 0 ∧ v ∈ A.solutions D s) :
    ∃ B, Represents D B s ∧ size B ≤ Module.finrank ℂ S := by
  classical
  obtain ⟨v, hS, hv, hwin, he⟩ := A.joint_winner i hs hw
  obtain ⟨w, hw, hl⟩ := A.weights hv hwin i he
  obtain ⟨B, hb, hlink⟩ := normalized_selected (A.model hv hwin)
  let : Finite B.range := finite_image B
  let := Fintype.ofFinite B.range
  have hpre (t : B.range) : ∃ x : G, B (relabel D i x) = t.val := by
    obtain ⟨x, hx⟩ := t.2
    exact ⟨(relabel D i).symm x, by rw [AddEquiv.apply_symm_apply, hx]⟩
  choose r hr using hpre
  have hd : Function.Injective (fun t => w (r t)) := by
    intro a b hab
    exact Subtype.ext ((hr a).symm.trans ((hlink i _ _ (hl _ _ hab)).trans (hr b)))
  refine ⟨B, hb, ?_⟩
  rw [size, Nat.card_eq_fintype_card]
  exact separated_bound (A.row D) (fun t => w (r t)) (fun t => A.U i (r t) v)
    (fun t => (map_ne_zero_iff _ (A.U i (r t)).injective).mpr hv)
    (fun t => hw (r t)) hd (fun t => (hs (r t)).1 v hS)

end Frame

end FourDimension
