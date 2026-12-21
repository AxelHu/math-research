import PlanarPins.Flow

/-! A finite rounded reference. Mutual information is controlled by the distance cell plus only the reference loss. -/

noncomputable section
open Set Filter SharpProfiles SpreadProjections PinnedProfiles PairedEntropy IrregularPins Real
open scoped Classical

namespace PlanarPins


variable {Ω A B I J : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype I] [Fintype J] (Q P R : Law Ω)

def Density (K : ℝ) := ∀ x, Q.w x ≤ exp K * P.w x

theorem Density.ac {K : ℝ} (h : Density Q P K) : Q.Dominated P := by
  intro x hx
  exact pos_of_mul_pos_right (hx.trans_le (h x)) (exp_pos _).le

theorem Density.cost {K : ℝ} (h : Density Q P K) : Q.kl P ≤ K := by
  rw [Law.kl,←Q.ev_const K]
  refine Q.ev_mono fun x hx => ?_
  exact (log_le_log (div_pos hx (h.ac _ _ _ hx))
    ((div_le_iff₀ (h.ac _ _ _ hx)).mpr (h x))).trans_eq (log_exp _)

theorem Density.trans {K M : ℝ} (h : Density Q P K) (h' : Density P R M) :
    Density Q R (K+M) := by
  intro x
  rw [exp_add,mul_assoc]
  exact (h x).trans (mul_le_mul_of_nonneg_left (h' x) (exp_pos _).le)

theorem Density.mass {K : ℝ} (h : Density Q P K) (E : Ω → Prop) :
    Q.mass E ≤ exp K * P.mass E := by
  rw [Law.mass,Law.mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases he : E x
  · simpa only [if_pos he] using h x
  · simp [he]

def Rounded (F : Ω → A) (D : Ω → I) (C : Ω → J) (Y : Ω → B) :=
  ∀ x, 0 < R.w x →
    (R.fibre (bundle F C) (bundle F C x)).massAt D x =
    (R.fibre (history F C Y) (history F C Y x)).massAt D x

theorem rounding (F : Ω → A) (D : Ω → I) (C : Ω → J) (Y : Ω → B)
    {K M : ℝ} (h : Density Q P K) (h' : Density P R M)
    (hr : Rounded R F D C Y) :
    flow Q F D Y ≤ givenH Q F C + (K+M) := by
  have he := h.trans _ _ _ h'
  exact (flow_gate Q F D C Y).trans (add_le_add le_rfl
    ((conditional_bound Q R (he.ac _ _) (bundle F C) D Y hr).trans (he.cost _ _)))

theorem noise (W : Ω → A) (C : Ω → J) (E : Ω → Prop)
    {K c l : ℝ} (h : Density Q P K) (hc : 0 ≤ c) (hl : 0 ≤ l) (hb : branching W C l)
    (hg : ∀ x, 0 < Q.w x → ((selected Q W C E x).card:ℝ) ≤ exp c) :
    givenH Q W C ≤ log 2 + c + l*(exp K * P.mass (fun x => ¬E x)) := by
  have he : Q.ev (letters Q W C E) ≤ c := by
    rw [←Q.ev_const c]
    exact Q.ev_mono fun x hx => (log_le_log (size_pos _)
      (size_small (one_le_exp_iff.mpr hc) (hg x hx))).trans_eq (log_exp _)
  exact (givenH_subset Q E hl hb).trans
    (add_le_add (add_le_add le_rfl he) (mul_le_mul_of_nonneg_left (h.mass _ _ _) hl))

end PlanarPins
