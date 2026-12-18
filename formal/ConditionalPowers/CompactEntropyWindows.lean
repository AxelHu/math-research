import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! Compactness cost in the uniform entropy-rate step. Each parameter
can use a different fixed block size. Uniform Cesaro input for each
chosen block then loses only a single bounded residual constant. -/
noncomputable section
namespace ConditionalPowers.CompactEntropyWindows
open Set Finset

variable {X Y : Type*} [TopologicalSpace X]

theorem compact_window_rate (K : Set X) (hK : IsCompact K)
    (b : ℕ→X→ℝ) (hB : ∀ j,Continuous (b j))
    (A : X→Y→ℕ→ℝ) (u : ℝ)
    (hWitness : ∀ x∈K, ∃ j,u<b j x)
    (hWindow : ∀ j ε, 0<ε → ∃ C : ℝ, 0≤C ∧
      ∀ x∈K, ∀ (y : Y) (n : ℕ),(n:ℝ)*(b j x-ε)-C≤A x y n) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈K, ∀ (y : Y) (n : ℕ),(n:ℝ)*u-C≤A x y n := by
  classical
  let S := ℕ×{ε : ℝ // 0<ε}
  let U (i : S) := (b i.1)⁻¹' Ioi (u+i.2.val)
  have hU (i : S) : IsOpen (U i) := isOpen_Ioi.preimage (hB i.1)
  have hCov : K ⊆ ⋃ i,U i := by
    intro x hx
    obtain ⟨j,hj⟩ := hWitness x hx
    let ε := (b j x-u)/2
    refine mem_iUnion.mpr ⟨⟨j,ε,by dsimp only [ε]; linarith⟩,?_⟩
    change u+ε<b j x
    dsimp only [ε]
    linarith
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U hU hCov
  choose C hC hE using fun i : S => hWindow i.1 i.2.val i.2.property
  let M : ℝ := ∑ i∈F,C i
  refine ⟨M,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro x hx y n
  have xe := hF hx
  simp only [Set.mem_iUnion] at xe
  obtain ⟨i,hi,hxi⟩ := xe
  have hxin : u+i.2.val<b i.1 x := hxi
  have hRate : (n:ℝ)*u≤(n:ℝ)*(b i.1 x-i.2.val) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hCost : C i≤M := Finset.single_le_sum (fun j _=>hC j) hi
  exact (sub_le_sub hRate hCost).trans (hE i x hx y n)

theorem compact_cesaro_rate (K : Set X) (hK : IsCompact K)
    (b : ℕ→X→ℝ) (hB : ∀ j,Continuous (b j)) (D : ℕ→ℝ)
    (hD : ∀ j x, x∈K → b j x≤D j)
    (A : X→Y→ℕ→ℝ) (hA : ∀ x y n,0≤A x y n) (u : ℝ)
    (E : ℕ→X→Y→ℕ→ℝ) (C₀ : ℕ→ℝ) (hC₀ : ∀ j,0≤C₀ j)
    (hWitness : ∀ x∈K, ∃ j,u<b j x)
    (hAvg : ∀ j ε, 0<ε → ∃ N : ℕ, ∀ m≥N, ∀ x∈K, ∀ y,
      (m:ℝ)*(b j x-ε)≤∑ t∈Finset.range m,E j x y t)
    (hBlock : ∀ j n x y,
      (∑ t∈Finset.range (n-j),E j x y t)-C₀ j≤A x y n) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈K, ∀ (y : Y) (n : ℕ),(n:ℝ)*u-C≤A x y n := by
  apply compact_window_rate K hK b hB A u hWitness
  intro j ε hε
  obtain ⟨N,hN⟩ := hAvg j ε hε
  let R := max 0 (D j)
  have hR : 0≤R := le_max_left _ _
  let C := C₀ j+((N+j:ℕ):ℝ)*R
  have hRate (x : X) (hx : x∈K) : b j x-ε≤R :=
    (sub_le_self _ hε.le).trans ((hD j x hx).trans (le_max_right _ _))
  refine ⟨C,add_nonneg (hC₀ j) (mul_nonneg (by positivity) hR),?_⟩
  intro x hx y n
  by_cases hs : N+j≤n
  · have hJ : j≤n := le_trans (Nat.le_add_left _ _) hs
    have hRem : N≤n-j := by omega
    have h1 := hN (n-j) hRem x hx y
    have h2 := hBlock j n x y
    refine le_trans ?_ ((sub_le_sub_right h1 _).trans h2)
    have h3 := mul_le_mul_of_nonneg_left (hRate x hx) (Nat.cast_nonneg j)
    have h4 : (j:ℝ)*R≤((N+j:ℕ):ℝ)*R := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_left j N)) hR
    rw [Nat.cast_sub hJ]
    dsimp only [C]
    nlinarith only [h3,h4]
  · have hn : n≤N+j := by omega
    have h₁ := mul_le_mul_of_nonneg_left (hRate x hx) (Nat.cast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ)≤((N+j:ℕ):ℝ)) hR
    refine le_trans ?_ (hA x y n)
    dsimp only [C]
    linarith only [h₁,h₂,hC₀ j]

#print axioms compact_window_rate
#print axioms compact_cesaro_rate
end ConditionalPowers.CompactEntropyWindows
