import SpreadProjections.Expectation

/-! Relative entropy for real finite laws, with null atoms and arbitrary finite observations. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


open Real

namespace Law

variable {Ω H K : Type*} [Fintype Ω] (ν μ : Law Ω)

def Dominated : Prop := ∀ x, 0 < ν.w x → 0 < μ.w x

def kl := ν.ev (fun x => log (ν.w x / μ.w x))

theorem entropy_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hac : 0 < x → 0 < y) : x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy
  have hp := hac hx
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hx)) hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one, log_div hp.ne' hx.ne'] at h
  rw [log_div hx.ne' hp.ne']
  linarith

theorem kl_nonneg (hac : ν.Dominated μ) : 0 ≤ ν.kl μ := by
  have h := sum_le_sum (s := univ) fun x _ =>
    entropy_tangent (ν.nonneg x) (μ.nonneg x) (hac x)
  rw [sum_sub_distrib, ν.total, μ.total, sub_self] at h
  exact h

theorem positive_atom (E : Ω → Prop) (he : 0 < ν.mass E) : ∃ x, E x ∧ 0 < ν.w x := by
  by_contra hn
  apply he.not_ge
  unfold mass
  refine sum_nonpos fun x _ => ?_
  split
  next h => exact le_of_not_gt (fun hx => hn ⟨x,h,hx⟩)
  next => exact le_rfl

theorem mass_dom (hac : ν.Dominated μ) (E : Ω → Prop) (he : 0 < ν.mass E) : 0 < μ.mass E := by
  obtain ⟨x,hx,hp⟩ := ν.positive_atom E he
  exact μ.mass_of_mem E (hac x hp) hx

def read [Fintype H] (f : Ω → H) : Law H where
  w h := ν.mass (fun x => f x = h)
  nonneg _ := ν.mass_nonneg _
  total := by
    have h := ν.mass_partition f (fun _ => True)
    simpa [ν.mass_true] using h.symm

theorem read_dom [Fintype H] (hac : ν.Dominated μ) (f : Ω → H) :
    (ν.read f).Dominated (μ.read f) := fun _ => ν.mass_dom μ hac _

theorem ext (hw : ν.w = μ.w) : ν = μ := by
  cases ν
  cases μ
  congr

theorem read_id : ν.read id = ν := by
  have h : (ν.read id).w = ν.w := by
    funext x
    simp only [read,mass,id_eq]
    exact Fintype.sum_ite_eq' x ν.w
  exact ext _ _ h

def cost [Fintype H] (f : Ω → H) := (ν.read f).kl (μ.read f)

theorem cost_nonneg [Fintype H] (hac : ν.Dominated μ) (f : Ω → H) : 0 ≤ ν.cost μ f :=
  kl_nonneg _ _ (ν.read_dom μ hac f)

theorem cost_eq [Fintype H] (f : Ω → H) :
    ν.cost μ f = ν.ev (fun x => log (ν.massAt f x / μ.massAt f x)) := by
  exact (ν.ev_by_label f (fun h => log ((ν.read f).w h / (μ.read f).w h))).symm

theorem cost_id : ν.cost μ id = ν.kl μ := by rw [cost, ν.read_id, μ.read_id]

theorem fibre_dom (hac : ν.Dominated μ) (f : Ω → H) {x} (hx : 0 < ν.w x) :
    (ν.fibre f (f x)).Dominated (μ.fibre f (f x)) := by
  intro y hy
  obtain ⟨he,hp⟩ := ν.in_fibre f hx hy
  rw [μ.fibre_eq f (hac x hx) he]
  exact div_pos (hac y hp) (μ.massAt_pos f (hac x hx))

end Law

end SpreadProjections
