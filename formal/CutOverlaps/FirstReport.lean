import CutOverlaps.ComponentTower

/-! The coarse report at level zero follows from any spelling
report at the slightly larger double exponential exponent c+1.
The report supplied here need not separate any pair of products. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components
open Cells

variable {A M : Type*} [MeasurableSpace A] [Monoid M] [MetricSpace M] {f : A → M}

theorem entropy_refinement (p : Process A) {R P : Cells (Path A)} (h : R.refines P) :
    entropyOf p P ≤ entropyOf p R := by
  have eq : R.pair P = R := Cells.ext fun x => inter_eq_left.mpr (h x)
  have zero : entropy p.law univ P R = 0 := by
    simp only [entropy,score,eq,sub_self,integral_zero]
  have e := swap_cost p P R
  have u := entropy_nonneg p.law MeasurableSet.univ R P
  linarith only [e,u,zero]

def Accurate (f : A → M) (n : ℕ) (P : Cells (Path A)) (δ : ℝ) : Prop :=
  ∀ x y, x ∈ P.atPoint y → dist (multiply f n x) (multiply f n y) ≤ δ

def Apart (f : A → M) (n : ℕ) (P : Cells (Path A)) (δ : ℝ) : Prop :=
  ∀ x y, x ∉ P.atPoint y → δ ≤ dist (multiply f n x) (multiply f n y)

def ExpReports (f : A → M) (p : Process A) (S : ℝ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ P : Cells (Path A),
      Accurate f n P (tolerance (magnitude (c*n))) ∧ entropyOf p P ≤ (S+err n) * (n:ℝ)

variable [Fintype A] [Nonempty A] {n c : ℕ}

omit [MeasurableSpace A] in
theorem coarse_gap (hc : 0 < c) (hm : Fintype.card A ≤ n) :
    tolerance (magnitude ((c+1)*n)) ≤ cutoff A n (tolerance (scale c n 0)) := by
  let m := Fintype.card A
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [cutoff_eq,le_div_iff₀ (pow_pos pos _),mul_comm]
  have rise : (m:ℝ) ≤ 2^m := by exact_mod_cast m.lt_two_pow_self.le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le rise _) (tolerance_pos _).le).trans ?_
  rw [←pow_mul,tolerance_cost]
  apply tolerance_anti
  rw [scale,width,pow_zero,mul_one,Nat.succ_mul,magnitude,magnitude,pow_add,Nat.cast_mul]
  have lo : (m:ℝ) ≤ 2^(c*n) := by
    exact_mod_cast (hm.trans (Nat.le_mul_of_pos_left _ hc)).trans (c*n).lt_two_pow_self.le
  have large : (n:ℝ) + 1 ≤ 2^n := by exact_mod_cast n.lt_two_pow_self
  linarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left large (by positivity : (0:ℝ) ≤ 2^(c*n))]

variable [MeasurableSingletonClass A] {S : ℝ} {p : Process A}

theorem coarse_refines {P : Cells (Path A)} (hc : 0 < c) (hm : Fintype.card A ≤ n)
    (h : Accurate f n P (tolerance (magnitude ((c+1)*n)))) :
    P.refines ((Q f c n).reading 0) := by
  intro y x hx
  exact report_link ((h x y hx).trans (coarse_gap hc hm))

theorem ExpReports.level_zero (reports : ExpReports f p S) (hc : 0 < c) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, entropyOf p ((Q f c n).reading 0) ≤ (S+err n) * (n:ℝ) := by
  obtain ⟨err,lim,good⟩ := reports (c+1) (Nat.succ_pos _)
  refine ⟨err,lim,?_⟩
  filter_upwards [good,eventually_ge_atTop (Fintype.card A)] with n h hm
  obtain ⟨P,acc,bound⟩ := h
  exact (entropy_refinement p (coarse_refines hc hm acc)).trans bound

end CutOverlaps.Components
