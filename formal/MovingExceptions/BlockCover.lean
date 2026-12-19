import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-! Synchronized covers for a fixed product of line sets. No
separation is needed for the dimension upper bound. -/
noncomputable section
namespace MovingExceptions.Fixed
open Module Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal


structure LineCover (m d q : ℕ) (K : Set ℝ) : Prop where
  size : 1 < m
  unit : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1
  cover : ∃ (r : ℝ) (f : Fin m → ℝ → ℝ), 0 ≤ r ∧ r^d ≤ ((m : ℝ)^q)⁻¹ ∧
    (∀ i x y, dist (f i x) (f i y) ≤ r * dist x y) ∧
      K ⊆ ⋃ i, f i '' K

variable {m d q : ℕ} {K : Set ℝ}

theorem LineCover.of_affine (hm : 1 < m) (hk : K ⊆ Set.Icc (0:ℝ) 1)
    (b s : Fin m → ℝ) (r : ℝ) (hr : 0 ≤ r) (hsize : r^d ≤ ((m : ℝ)^q)⁻¹)
    (hs : ∀ i, |s i| ≤ r) (he : K = ⋃ i, (fun x => b i + s i * x) '' K) :
    LineCover m d q K := by
  refine ⟨hm,?_,r,fun i x => b i + s i * x,hr,hsize,?_,he.subset⟩
  · intro x hx y hy
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [(hk hx).1,(hk hy).2],by linarith [(hk hx).2,(hk hy).1]⟩
  intro i x y
  rw [Real.dist_eq,Real.dist_eq,show b i + s i*x - (b i + s i*y) = s i * (x-y) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)

def depth (m N d : ℕ) := d * (Nat.log m N + 1)
abbrev Addresses (m N d : ℕ) := Fin (depth m N d) → Fin m

theorem addresses_le (m N d : ℕ) (hn : 0 < N) :
    Fintype.card (Addresses m N d) ≤ m^d * N^d := by
  unfold Addresses
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,depth]
  rw [Nat.mul_comm d, pow_mul,pow_succ,← mul_pow,mul_comm]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left m (Nat.pow_log_le_self _ hn.ne')) _

theorem LineCover.blocks (h : LineCover m d q K) (N : ℕ) (hn : 0 < N) :
    ∃ C : Addresses m N d → Set ℝ, K ⊆ ⋃ j, C j ∧
      ∀ j, ∀ x ∈ C j, ∀ y ∈ C j, dist x y ≤ ((N : ℝ)^q)⁻¹ := by
  obtain ⟨r,f,hr,hs,hf,he⟩ := h.cover
  have full (l : ℕ) : ∃ C : (Fin l → Fin m) → Set ℝ, K ⊆ ⋃ j, C j ∧
      ∀ j, ∀ x ∈ C j, ∀ y ∈ C j, dist x y ≤ r^l := by
    induction l with
    | zero =>
      refine ⟨fun _ => K,fun x hx => mem_iUnion.mpr ⟨Fin.elim0,hx⟩,
        fun _ x hx y hy => ?_⟩
      simpa using h.unit x hx y hy
    | succ l ih =>
      obtain ⟨C,hc,hd⟩ := ih
      refine ⟨fun j => f (j 0) '' C (Fin.tail j),?_,?_⟩
      · intro x hx
        obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp (he hx)
        obtain ⟨j,hj⟩ := mem_iUnion.mp (hc hy)
        refine mem_iUnion.mpr ⟨Fin.cons i j,y,?_,rfl⟩
        simpa using hj
      · rintro j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [pow_succ']
        exact (hf _ x y).trans (mul_le_mul_of_nonneg_left (hd _ x hx y hy) hr)
  obtain ⟨C,hc,hd⟩ := full (depth m N d)
  refine ⟨C,hc,fun j x hx y hy => (hd j x hx y hy).trans ?_⟩
  let a := Nat.log m N + 1
  have hN : (N : ℝ) ≤ (m : ℝ)^a := by exact_mod_cast (Nat.lt_pow_succ_log_self h.size N).le
  rw [depth,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hr _) hs a).trans ?_
  rw [inv_pow,← pow_mul,Nat.mul_comm,pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hN q)

end MovingExceptions.Fixed
