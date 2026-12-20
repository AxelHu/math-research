import LatticeStationarity.LogGap

/-! Transfer the bound across a field embedding by considering all
digit coordinates in one basis. The coordinate list is finite even
when the larger field has infinite degree. -/

noncomputable section

namespace LatticeStationarity

open Finset Module

variable {K L : Type*} [Field K] [Field L]

section

variable [Algebra K L]

theorem linear_expansion (f : L →ₗ[K] K) (β : K) (a : ℕ → L) (n : ℕ) :
    f (expansion (algebraMap K L β) a n) = expansion β (fun i => f (a i)) n := by
  simp only [expansion, map_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_comm, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem Cancellation.project {S : Finset L} {D : Finset K} {β : K}
    {z : L} {n g : ℕ} (h : Cancellation S (algebraMap K L β) n g z)
    (f : L →ₗ[K] K) (hf : ∀ s ∈ S, f s ∈ D) :
    Cancellation D β n g (f z) := by
  obtain ⟨⟨a,ha,he⟩,m,b,hb,he'⟩ := h
  constructor
  · refine ⟨fun i => f (a i), fun i hi => hf _ (ha i hi), ?_⟩
    rw [he, ← map_inv₀, linear_expansion]
  · refine ⟨m,fun i => f (b i),fun i hi => hf _ (hb i hi), ?_⟩
    rw [← map_neg, he', ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul,
        linear_expansion]

theorem GapProperty.extend {β : K} {cost : ℝ → ℕ → ℝ} (h : GapProperty β cost) :
    GapProperty (algebraMap K L β) cost := by
  classical
  intro S
  let B := Basis.ofVectorSpace K L
  have hs : (⋃ s ∈ S, Set.range (B.repr s)).Finite :=
    S.finite_toSet.biUnion fun s _ => (B.repr s).finite_range
  obtain ⟨A,ha,hp⟩ := h hs.toFinset
  refine ⟨A,ha,?_⟩
  intro n g z hg hc
  apply B.ext_elem
  intro i
  rw [map_zero, Finsupp.zero_apply]
  exact hp n g _ hg (hc.project (B.coord i) fun s hS => by
    rw [Basis.coord_apply, Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hS ⟨i,rfl⟩)

end

theorem GapProperty.map {β : K} {cost : ℝ → ℕ → ℝ} (h : GapProperty β cost)
    (φ : K →+* L) : GapProperty (φ β) cost := by
  letI := φ.toAlgebra
  exact h.extend (L := L)

end LatticeStationarity
