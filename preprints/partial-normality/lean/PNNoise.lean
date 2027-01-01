import PNDigits

/-! # Finite digit products and the countable exceptional set -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

structure Noise (b : ℕ) where
  phi : ℝ → ℝ
  cont : Continuous phi
  nonneg : ∀ t, 0 ≤ phi t
  unit : ∀ t, phi t ≤ 1
  δ : ℝ
  small : ((b:ℝ)+1)*δ ≤ 1
  q : ℝ
  q0 : 0 ≤ q
  q1 : q < 1
  loss : ∀ t, q < phi t → ∃ z : ℤ, |t-z| < δ

namespace Noise
variable {b : ℕ} (D : Noise b)

def test (k : ℕ) (x : ℝ) := ∏ j ∈ range k, D.phi ((b:ℝ)^j*x)

theorem test_zero (x : ℝ) : D.test 0 x = 1 := by simp [test]

theorem test_step (k : ℕ) (x : ℝ) :
    D.test (k+1) x = D.test k x * D.phi ((b:ℝ)^k*x) := by
  exact prod_range_succ _ _

theorem test_continuous (k : ℕ) : Continuous (D.test k) := by
  exact continuous_finset_prod _ (fun j _ =>
    D.cont.comp (continuous_const.mul continuous_id))

theorem test_nonneg (k : ℕ) (x : ℝ) : 0 ≤ D.test k x :=
  prod_nonneg (fun _ _ => D.nonneg _)

theorem test_mono (x : ℝ) : Antitone (fun k => D.test k x) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [D.test_step]
  exact mul_le_of_le_one_right (D.test_nonneg _ _) (D.unit _)

theorem test_exception {x e : ℝ} (hb : 1 < b) (he : 0 < e)
    (h : ∀ k, e ≤ D.test k x) : finiteDigits b x := by
  by_contra hn
  have freq (k : ℕ) : ∃ i ≥ k, D.phi ((b:ℝ)^i*x) ≤ D.q := by
    by_contra! none
    exact hn (stable hb D.small k (fun i hi => D.loss _ (none i hi)))
  have decay (n : ℕ) : ∃ k, D.test k x ≤ D.q^n := by
    induction n with
    | zero => exact ⟨0, by simp [D.test_zero]⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨i,hi,low⟩ := freq k
      refine ⟨i+1,?_⟩
      rw [D.test_step,pow_succ]
      exact mul_le_mul ((D.test_mono x hi).trans hk) low (D.nonneg _) (pow_nonneg D.q0 _)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he D.q1
  obtain ⟨k,hk⟩ := decay n
  exact hn.not_ge ((h k).trans hk)

end Noise

theorem detection (p : Pair) (D : Noise p.b) {e : ℝ} (he : 0 < e) :
    ∃ (K C : ℕ) (r : ℝ), 0 < r ∧ ∀ N : ℕ, ∃ s : Finset ℕ,
      (s.card : ℝ) ≤ e * N + C ∧
      ∀ i < N, i ∉ s → ∀ w : p.Space, dist (p.z i) w < r → D.test K w < e := by
  let F : Set p.Space := {x | finiteDigits p.b x}
  have hF : F.Countable := (countable_digits p.hb).preimage Subtype.val_injective
  obtain ⟨y,hy⟩ := (hF.insert (p.z 0)).exists_eq_range ⟨p.z 0, Set.mem_insert _ _⟩
  let H : ℕ → p.Space → ℝ := fun k x => D.test k x
  have hc (k : ℕ) : Continuous (H k) :=
    (D.test_continuous k).comp continuous_subtype_val
  have hy' : ∀ x, (∀ k, e ≤ H k x) → x ∈ Set.range y := by
    intro x hx
    rw [← hy]
    exact Set.mem_insert_of_mem _ (show x ∈ F from D.test_exception p.hb he hx)
  obtain ⟨K,C,r,hr,h⟩ := rare p.z p.segment H hc y he hy'
  refine ⟨K,C,r,hr, fun N => ?_⟩
  obtain ⟨s,hs,rest⟩ := h N
  refine ⟨s,hs,fun i hi miss w hw => ?_⟩
  obtain ⟨j,hj,small⟩ := rest i hi miss w hw
  exact lt_of_le_of_lt (D.test_mono w hj) small

end Normality
