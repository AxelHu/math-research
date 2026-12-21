import SpreadProjections.Entropy

/-! Read relative entropy down a second tree in the opposite order. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections

open Real

namespace Law

variable {Ω H K : Type*} [Fintype Ω] (ν μ : Law Ω)

theorem fibre_child {f : Ω → H} {g : Ω → K} (href : Refines f g)
    {x y} (hx : 0 < ν.w x) (hy : f y = f x) :
    (ν.fibre f (f x)).massAt g y = ν.massAt g y / ν.massAt f x := by
  unfold massAt mass
  simp only [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : g z = g y
  · simp only [if_pos he]
    rw [ν.fibre_eq f hx ((href z y he).trans hy)]
    rfl
  · simp [he]

def localCost [Fintype K] (f : Ω → H) (g : Ω → K) (x : Ω) :=
  (ν.fibre f (f x)).cost (μ.fibre f (f x)) g

theorem localCost_nonneg [Fintype K] (hac : ν.Dominated μ) (f : Ω → H) (g : Ω → K)
    {x} (hx : 0 < ν.w x) : 0 ≤ ν.localCost μ f g x :=
  cost_nonneg _ _ (ν.fibre_dom μ hac f hx) g

theorem log_chain (hac : ν.Dominated μ) {f : Ω → H} {g : Ω → K} (href : Refines f g)
    {x y} (hx : 0 < ν.w x) (hy : 0 < (ν.fibre f (f x)).w y) :
    log ((ν.fibre f (f x)).massAt g y / (μ.fibre f (f x)).massAt g y) =
      log (ν.massAt g y / μ.massAt g y) - log (ν.massAt f y / μ.massAt f y) := by
  obtain ⟨he,hp⟩ := ν.in_fibre f hx hy
  have nv := ν.massAt_pos f hx
  have mv := μ.massAt_pos f (hac _ hx)
  have nw := ν.massAt_pos g hp
  have mw := μ.massAt_pos g (hac _ hp)
  rw [ν.fibre_child href hx he, μ.fibre_child href (hac _ hx) he,
    show ν.massAt f y = ν.massAt f x by rw [massAt, massAt, he],
    show μ.massAt f y = μ.massAt f x by rw [massAt, massAt, he],
    log_div (div_pos nw nv).ne' (div_pos mw mv).ne',
    log_div nw.ne' nv.ne', log_div mw.ne' mv.ne',
    log_div nw.ne' mw.ne', log_div nv.ne' mv.ne']
  ring

theorem chain_rule [Fintype H] [Fintype K] (hac : ν.Dominated μ)
    {f : Ω → H} {g : Ω → K} (href : Refines f g) :
    ν.ev (ν.localCost μ f g) = ν.cost μ g - ν.cost μ f := by
  rw [cost_eq, cost_eq, ← ev_sub, ← ν.ev_conditional f (fun x =>
    log (ν.massAt g x / μ.massAt g x) - log (ν.massAt f x / μ.massAt f x))]
  apply ν.ev_congr
  intro x hx
  rw [localCost, cost_eq, conditional]
  exact ev_congr _ fun _ hy => ν.log_chain μ hac href hx hy

theorem data_processing [Fintype H] [Fintype K] (hac : ν.Dominated μ)
    {f : Ω → H} {g : Ω → K} (href : Refines f g) : ν.cost μ f ≤ ν.cost μ g := by
  apply sub_nonneg.mp
  rw [← ν.chain_rule μ hac href, ← ν.ev_const 0]
  exact ν.ev_mono fun _ hx => ν.localCost_nonneg μ hac f g hx

theorem cost_le [Fintype H] (hac : ν.Dominated μ) (f : Ω → H) :
    ν.cost μ f ≤ ν.kl μ :=
  (ν.data_processing μ hac (g := id) (f := f)
    (fun _ _ h => congrArg f h)).trans_eq (ν.cost_id μ)

end Law

end SpreadProjections
