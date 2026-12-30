module

public import PriceAccess.Kernel

/-! Exact contraction optimum on the doubled word tensor against its unphased version. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Access

open OrderedPhases OrderedPhases.Power

variable {p : ℕ} [Fact p.Prime]
  {X D J : Type} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup D] [Module (ZMod p) D]
  [Fintype J] [Fintype D] [Fintype X]
  (L : X →ₗ[ZMod p] (J → D)) (μ : Law X) (f : X → Circle)

def Contracts (A : J → D → D → ℂ) : Prop :=
  ∀ j (v : D → ℂ), ∑ y, ‖∑ u, A j u y * v u‖^2 ≤ ∑ u, ‖v u‖^2

variable {A B : J → D → D → ℂ}

omit [Fintype J] [AddCommGroup D] in
theorem Contracts.column (h : Contracts A) (j : J) (u : D) :
    ∑ y, ‖A j u y‖^2 ≤ 1 := by
  classical
  simpa [mul_ite,apply_ite (fun z : ℂ => ‖z‖),ite_pow] using h j (fun t => if u = t then 1 else 0)

omit [Fintype J] [AddCommGroup D] in
theorem both (ha : Contracts A) (hb : Contracts B) :
    Columns (fun j u y => A j u y * B j u y) := by
  intro j u
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y => ‖A j u y‖) (fun y => ‖B j u y‖)
  have he := hc.trans (mul_le_mul (ha.column j u) (hb.column j u)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  simp only [norm_mul]
  nlinarith only [he]

variable [DecidableEq D]

def diagTest (h : J → D → Ball) (j : J) (u y : D) : ℂ :=
  if u = y then (h j u).val else 0

omit [Fintype J] [AddCommGroup D] in
theorem diag_contracts (h : J → D → Ball) : Contracts (diagTest h) := by
  intro j v
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [diagTest,ite_mul,zero_mul,Fintype.sum_ite_eq',norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (h j y).property) 2

omit [Fintype D] in
theorem diag_payoff (hi : Function.Injective L) (h : J → D → Ball) :
    overlap L μ f (fun j u y =>
        diagTest h j u y * diagTest (fun _ _ => neutral) j u y) =
      payoff (fun j x => L x j) μ f h := by
  unfold payoff overlap
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [diagTest,neutral]
  · intro y _ hne
    obtain ⟨j,hj⟩ := not_forall.mp (mt (fun e => hi (funext e)) (Ne.symm hne))
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [diagTest,hj])
  simp

/-- Independent contractions act at all copies of the readout.
Each of the two receiving parties may mix the entire register. -/
theorem doubled (hi : Function.Injective L) :
    IsGreatest {r | ∃ A B : J → D → D → ℂ, Contracts A ∧ Contracts B ∧
      r = ‖overlap L μ f (fun j u y => A j u y * B j u y)‖}
      (value (fun j x => L x j) μ f) := by
  classical
  constructor
  · obtain ⟨h,hh⟩ := attained (fun j x => L x j) μ f
    refine ⟨_,_,diag_contracts h,diag_contracts (fun _ _ => neutral),?_⟩
    rw [diag_payoff L μ f hi,hh]
  · rintro _ ⟨A,B,ha,hb,rfl⟩
    exact overlap_le _ _ _ _ hi (both ha hb)

end PhasePrices.Access
