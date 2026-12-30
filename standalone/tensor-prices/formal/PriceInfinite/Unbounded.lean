module

public import PriceInfinite.Circle

/-! Finite profiles on a fixed list have no uniform bound, even
simultaneously on an arbitrary finite prefix of positive orders. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → G →+ H} {f : G → A}
variable [Fintype G] [IsDivisibleBy A ℕ] {p s r n : ℕ}

/-- Joint locality implies an explicit torsion bound over any finite
abelian input group, with no primary or rationality assumption. -/
theorem local_card_pow_of_joint
    (hf : Local (fun i => axes (n+1) (L i)) (dd (n+1) f)) :
    Local L (Fintype.card G ^ n • f) := by
  apply local_of_kills
  intro x hx
  obtain ⟨z,hz,he⟩ := correction_table (d := n) L hx
  have h := observe_kills_local hf z hz
  rw [eval_dd,he,map_nsmul] at h
  rw [eval_nsmul_phase,LinearMap.smul_apply]
  exact h

theorem spike_order_dvd_of_joint_degree {B : Type*} [AddCommGroup B]
    [IsDivisibleBy B ℕ] (hn : ¬ Local L f) (b : G) (t : B)
    (hr : 0 < r) (hle : r ≤ n+1)
    (h : ∃ g, Local (fun i => axes r (L i)) g ∧ DegreeLT (n+1) (dd r (spike b t)-g)) :
    addOrderOf t ∣ Fintype.card G ^ n := by
  have he := local_card_pow_of_joint (joint_terminal hr hle h)
  rw [spike_nsmul,local_spike_iff hn] at he
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr he

/-- The weight 1 / p^(sn+1) already forces every joint degree
through order n+1 to exceed n. All these degrees are still finite. -/
theorem high_finite_spike [hp : Fact p.Prime] (hcard : Fintype.card G = p^s)
    (hn : ¬ Local L f) (b : G) (n : ℕ) :
    let t : UnitAddCircle := ((1 / (p^(s*n+1) : ℕ) : ℝ) : UnitAddCircle)
    FiniteDegree L (spike b t) ∧
    (∀ r : ℕ, 0 < r → FiniteDegree (fun i => axes r (L i)) (dd r (spike b t))) ∧
    ∀ r : ℕ, 0 < r → r ≤ n+1 →
      ¬ ∃ g, Local (fun i => axes r (L i)) g ∧ DegreeLT (n+1) (dd r (spike b t)-g) := by
  intro t
  have ht : addOrderOf t = p^(s*n+1) :=
    AddCircle.addOrderOf_period_div (p := (1:ℝ)) (pow_pos hp.out.pos _)
  refine ⟨(finite_spike_iff hcard hn b t).mpr
    ⟨s*n+1,addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ht)⟩,
    fun _ hr => (joint_finite_spike_iff_order hcard hn b t hr).mpr ⟨_,ht⟩,?_⟩
  intro r hr hle h
  have hd := spike_order_dvd_of_joint_degree hn b t hr hle h
  rw [ht,hcard,← pow_mul] at hd
  exact (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self (s*n))).not_ge
    (Nat.le_of_dvd (pow_pos hp.out.pos _) hd)

end PhasePrices.Polar
