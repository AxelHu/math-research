module

public import PriceInfinite.Relations

/-! Single-point phases record the entire torsion obstruction.
On any nontrivial list a single site already detects every nonzero
coefficient, including coefficients of finite order. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra
open scoped Classical

variable {G H A B : Type*} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup A] [AddCommGroup B]
variable {ι : Type*} {L : ι → G →+ H} {f : G → A}
variable {p s r : ℕ}

/-- A phase supported at one point, in additive notation. -/
def spike (b : G) (t : B) (x : G) : B := if x = b then t else 0

omit [AddCommGroup G] in
theorem spike_nsmul (b : G) (t : B) (n : ℕ) :
    n • spike b t = spike b (n • t) := by
  funext x
  simp only [Pi.smul_apply,spike]
  split <;> simp

theorem eval_spike (b : G) (t : B) (x : Table ℤ G) :
    eval (spike b t) x = x.coeff b • t := by
  induction x using table_ind with
  | point a =>
    rw [eval_pt,pt,coeff_single,Finsupp.single_apply,spike]
    by_cases h : a = b
    · simp [h]
    · simp [h,Ne.symm h]
  | add x y hx hy =>
    rw [map_add,hx,hy,coeff_add,add_apply,add_smul]
  | smul a x hx =>
    rw [map_smul,hx,coeff_smul,smul_apply,smul_assoc]

variable [Fintype ι] [IsDivisibleBy A ℕ]

/-- A nonlocal function with divisible target supplies an integral
linear functional annihilating all local functions and splitting the
single-site map, even for an unrelated target group B. -/
theorem spike_retraction (hn : ¬ Local L f) (b : G) :
    ∃ x : Table ℤ G, (∀ g : G → B, Local L g → eval g x = 0) ∧
      ∀ t : B, eval (spike b t) x = t := by
  obtain ⟨x,hx,he⟩ := balanced_unit_of_nonlocal hn b
  exact ⟨x,fun _ h => observe_kills_local h _ hx,fun t => by rw [eval_spike,he,one_smul]⟩

theorem local_spike_iff (hn : ¬ Local L f) (b : G) (t : B) :
    Local L (spike b t) ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := spike_retraction (B := B) hn b
    exact (he t).symm.trans (hx _ h)
  rintro rfl
  exact ⟨0,fun x => by simp [spike]⟩

variable [Fintype G] [Nonempty ι] [IsDivisibleBy B ℕ] [hp : Fact p.Prime]

theorem finite_spike_iff (hcard : Fintype.card G = p^s)
    (hn : ¬ Local L f) (b : G) (t : B) :
    FiniteDegree L (spike b t) ↔ ∃ k : ℕ, p^k • t = 0 := by
  rw [finite_iff_primary hcard]
  simp only [spike_nsmul,local_spike_iff hn]

theorem joint_finite_spike_iff (hcard : Fintype.card G = p^s)
    (hn : ¬ Local L f) (b : G) (t : B) (hr : 0 < r) :
    FiniteDegree (fun i => axes r (L i)) (dd r (spike b t)) ↔
      ∃ k : ℕ, p^k • t = 0 := by
  rw [joint_finite_iff_primary hcard hr]
  simp only [spike_nsmul,local_spike_iff hn]

/-- No local correction has finite degree at any positive order. -/
def InfiniteProfile (L : ι → G →+ H) (f : G → A) : Prop :=
  ∀ r : ℕ, 0 < r → ¬ FiniteDegree (fun i => axes r (L i)) (dd r f)

theorem infinite_iff_nonprimary (hcard : Fintype.card G = p^s) :
    InfiniteProfile L f ↔ ∀ k : ℕ, ¬ Local L (p^k • f) := by
  constructor
  · intro h k hk
    exact h 1 (by decide) ((joint_finite_iff_primary hcard Nat.zero_lt_one).mpr ⟨k,hk⟩)
  intro h r hr hf
  obtain ⟨k,hk⟩ := (joint_finite_iff_primary hcard hr).mp hf
  exact h k hk

theorem infinite_spike_iff (hcard : Fintype.card G = p^s)
    (hn : ¬ Local L f) (b : G) (t : B) :
    InfiniteProfile L (spike b t) ↔ ∀ k : ℕ, p^k • t ≠ 0 := by
  rw [infinite_iff_nonprimary hcard]
  simp only [spike_nsmul,local_spike_iff hn]

/-- The additive order of a non-torsion element is zero. -/
theorem joint_finite_spike_iff_order (hcard : Fintype.card G = p^s)
    (hn : ¬ Local L f) (b : G) (t : B) (hr : 0 < r) :
    FiniteDegree (fun i => axes r (L i)) (dd r (spike b t)) ↔
      ∃ k : ℕ, addOrderOf t = p^k := by
  rw [joint_finite_spike_iff hcard hn b t hr]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow hp.out).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)
    exact ⟨j,he⟩
  rintro ⟨j,hj⟩
  exact ⟨j,addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hj)⟩

end PhasePrices.Polar
