import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! The compact jet step in the uniform analytic sublevel estimate.
All iterated Fréchet derivatives vanishing would force local zero by the
actual real analytic power series, then global zero by connectedness.
A finite subcover turns this pointwise fact into a uniform derivative
order and uniform positive lower bound. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformAnalyticJet
open Set Metric Filter Topology Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analyticity_local_zero_of_zero_jets {f : E→ℝ} {x : E} (h : AnalyticAt ℝ f x)
    (hz : ∀ n,iteratedFDeriv ℝ n f x=0) :
    f=ᶠ[𝓝 x] fun _=>0 := by
  obtain ⟨p,r,hp⟩ := h
  filter_upwards [eball_mem_nhds x hp.r_pos] with y hy
  have hD (n : ℕ) : p n (fun _=>y-x)=0 := by
    have He : iteratedFDeriv ℝ n f x (fun _=>y-x)=0 := by rw [hz]; simp
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace] at He
    simp only [Finset.sum_const,nsmul_eq_mul] at He
    exact (mul_eq_zero.mp He).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  have H := hp.hasSum_sub hy
  have H' : HasSum (fun _ : ℕ=>(0:ℝ)) (f y) := by simpa only [hD] using H
  exact H'.unique (hasSum_zero : HasSum (fun _ : ℕ=>(0:ℝ)) 0)

theorem some_nonzero_jet {Ω : Set E} (hΩ : IsPreconnected Ω)
    {f : E→ℝ} (hA : AnalyticOnNhd ℝ f Ω) {x : E} (hx : x∈Ω)
    (hnz : ∃ y∈Ω,f y≠0) : ∃ n,0<‖iteratedFDeriv ℝ n f x‖ := by
  by_contra! h
  have hz : ∀ n,iteratedFDeriv ℝ n f x=0 := fun n=>norm_eq_zero.mp (le_antisymm (h n) (norm_nonneg _))
  have hLoc := analyticity_local_zero_of_zero_jets (hA x hx) hz
  have hZero := hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ hx hLoc
  obtain ⟨y,hy,hy0⟩ := hnz
  exact hy0 (hZero hy)

theorem compact_uniform_nonzero_order {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (D : ℕ→X→ℝ) (hc : ∀ n,Continuous (D n)) (hpos : ∀ x,∃ n,0<D n x) :
    ∃ N : ℕ, ∃ a : ℝ,0<a ∧ ∀ x,∃ n≤N,a≤D n x := by
  classical
  let U (p : ℕ×ℕ) := {x : X | 1/((p.2:ℝ)+1)<D p.1 x}
  have hOpen (i : ℕ×ℕ) : IsOpen (U i) := isOpen_lt continuous_const (hc i.1)
  have hC : (Set.univ:Set X)⊆⋃ i,U i := by
    intro x _
    obtain ⟨n,hn⟩ := hpos x
    obtain ⟨k,hk⟩ := exists_nat_gt (1/D n x)
    refine mem_iUnion.mpr ⟨(n,k),?_⟩
    change 1/((k:ℝ)+1)<D n x
    have H := (div_lt_iff₀ hn).mp hk
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [H,hn])
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U hOpen hC
  let N := J.sup Prod.fst
  let B := J.sup Prod.snd
  refine ⟨N,1/((B:ℝ)+1),by positivity,fun x=>?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hJ (Set.mem_univ x))
  obtain ⟨hIJ,hx⟩ := mem_iUnion.mp hi
  have hi₁ : i.1≤N := Finset.le_sup hIJ
  have hi₂ : i.2≤B := Finset.le_sup hIJ
  have hB : (i.2:ℝ)+1≤(B:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hi₂
  exact ⟨i.1,hi₁,(one_div_le_one_div_of_le (by positivity) hB).trans hx.le⟩

/-- Joint continuity of the derivative norms on the compact parameter
and position set gives one uniform order and threshold. -/
theorem uniform_analytic_derivatives {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {Ω K : Set E} (hΩ : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (f : P→E→ℝ) (hA : ∀ p,AnalyticOnNhd ℝ (f p) Ω) (hnz : ∀ p,∃ y∈Ω,f p y≠0)
    (hcont : ∀ n,Continuous (fun z : P×K=>‖iteratedFDeriv ℝ n (f z.1) z.2‖)) :
    ∃ N : ℕ, ∃ a : ℝ,0<a ∧ ∀ p x,x∈K → ∃ n≤N,a≤‖iteratedFDeriv ℝ n (f p) x‖ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N,a,ha,H⟩ := compact_uniform_nonzero_order _ hcont
    (fun z : P×K => some_nonzero_jet hΩ (hA z.1) (hKΩ z.2.2) (hnz z.1))
  exact ⟨N,a,ha,fun p x hx=>H (p,⟨x,hx⟩)⟩


end MultiplicativeConvolutions.UniformAnalyticJet
