import IrregularPins.Conditional

/-! Codes, conditioning and the exchange of a coarse direction for a coarse pin cell. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω A B I J : Type*} [Fintype Ω] (Q : Law Ω)

theorem givenH_cap [Fintype A] [Fintype B] {f : Ω → A} {g : Ω → B}
    {D : ℝ} (hd : 0 ≤ D) (h : branching f g D) : givenH Q f g ≤ D := by
  rw [givenH_fibre,← Q.ev_const D]
  apply Q.ev_mono
  intro x hx
  have hs : ∀ y, 0 < (Q.fibre f (f x)).w y → g y ∈ children f g x :=
    fun y hy => mem_reached.mpr ⟨y,(Q.in_fibre f hx hy).1,rfl⟩
  exact (entropy_capacity _ _ _ hs).trans
    ((log_le_log (size_pos _) (size_small (one_le_exp_iff.mpr hd) (h x))).trans_eq (log_exp _))

theorem givenH_code [Fintype A] [Fintype B] (f : Ω → A) (g : Ω → B)
    (w : Ω → Law B) (c : Ω → B → ℝ) (hc : Known f c)
    (hp : ∀ x, 0 < Q.w x → exp (-c x (g x)) ≤ (w x).w (g x))
    (hw : Known f w) :
    givenH Q f g ≤ Q.ev (fun x => c x (g x)) := by
  rw [givenH_fibre,← Q.ev_conditional f (fun x => c x (g x))]
  apply Q.ev_mono
  intro x hx
  have hb (y) (hy : 0 < (Q.fibre f (f x)).w y) :
      exp (-c x (g y)) ≤ (w x).w (g y) := by
    obtain ⟨he,hy'⟩ := Q.in_fibre f hx hy
    rw [←hc _ _ he,← hw _ _ he]
    exact hp y hy'
  refine (entropy_code _ g (w x).w (c x) (w x).nonneg hb (w x).total.le).trans_eq ?_
  exact Law.ev_congr _ fun y hy => by rw [hc y x (Q.in_fibre f hx hy).1]

theorem conditioning [Fintype A] [Fintype B] [Fintype I]
    {f : Ω → A} {g : Ω → B} (h : Refines f g) (Y : Ω → I) :
    givenH Q g Y ≤ givenH Q f Y := by
  let w x := (Q.fibre f (f x)).read Y
  let c x i := -log ((w x).w i)
  have hw : Known g w := fun _ _ e => by unfold w; rw [h _ _ e]
  have hc : Known g c := fun _ _ e => by unfold c; rw [hw _ _ e]
  have hp (x) (hx : 0 < Q.w x) : exp (-c x (Y x)) ≤ (w x).w (Y x) := by
    have he : 0 < (Q.fibre f (f x)).w x := by
      rw [Q.fibre_eq f hx rfl]
      exact div_pos hx (Q.massAt_pos f hx)
    have hh : 0 < (w x).w (Y x) := (Q.fibre f _).massAt_pos Y he
    exact le_of_eq (by unfold c; rw [neg_neg,exp_log hh])
  rw [givenH_info Q f]
  exact givenH_code Q g Y w c hc hp hw

theorem swap_cost (f : Ω → A) (Y : Ω → I) (V : Ω → J) :
    givenH Q f Y + givenH Q (bundle f Y) V =
      givenH Q f V + givenH Q (bundle f V) Y := by
  rw [←givenH_chain,←givenH_chain]
  have h (i : Ω → I) (j : Ω → J) : Refines (bundle i j) (bundle j i) :=
    pair_ref (second_ref _ _) (first_ref _ _)
  exact le_antisymm (givenH_mono Q f (h Y V))
    (givenH_mono Q f (pair_ref (second_ref _ _) (first_ref _ _)))

/-- Revealing V in addition to a coarse Y can only reduce the remaining
cost of the fine Z. The price of dropping Y from the new prior is explicit. -/
theorem coarse_exchange [Fintype A] [Fintype I] [Fintype B] [Fintype J]
    (f : Ω → A) {Y : Ω → I} {Z : Ω → B} (h : Refines Y Z) (V : Ω → J) :
    givenH Q f Y + givenH Q (bundle f V) Z - givenH Q (bundle f V) Y ≤ givenH Q f Z := by
  have hh : Refines (bundle f Y) (bundle (bundle f V) Y) :=
    bundle_ref (first_ref _ _) (self_ref _)
  linarith only [givenH_add Q f h,givenH_add Q (bundle f V) h,conditioning Q hh Z]

end IrregularPins
