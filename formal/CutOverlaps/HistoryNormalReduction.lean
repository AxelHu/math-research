import CutOverlaps.HistoryNormalNest

/-! A failure of the scalar theorem produces a normalized system
with the same obstruction, on a finite alphabet of physical words.
No arithmetic or pressure input needs to be carried separately. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

open TestGeometry (product)
variable {D : ℝ} {I U V : Set ℂ} {q : ℂ}

variable {i : A}

structure Normal (F : OpenFamily Ω f) (K : Set ℂ) (D : ℝ) (I V : Set ℂ) (i : A) (q : ℂ) :
    Prop extends Nest F I V, LinearLetter Ω f D i q where
  core : Core F K
  shape : Shape Ω f D
  gap : Gap F K D
  bounded : Bornology.IsBounded Ω
  axis : D = 1 → AxisDomain Ω K f
  zero : 0 ∈ K

namespace Normal
variable (p : Normal F K D I V i q)
include p

omit [Nonempty A] in
theorem sub : K ⊆ interior I := by
  intro z hz
  obtain ⟨j,x,hx,rfl⟩ := p.core.back z hz
  exact p.trap j (subset_closure (mem_image_of_mem _ (p.core.sub hx)))

omit [Nonempty A] in
theorem room : 0 ∈ interior I := p.sub p.zero

omit [Nonempty A] in
theorem base : I ⊆ Ω := p.sys.inside.trans (interior_subset.trans p.inside)

theorem nonlinear : ¬ HolomorphicOverlaps.AffineIn Ω f := p.core.no_affine p.shape p.gap

theorem nonprojective : ¬ Fractional Ω f :=
  fun h => p.core.fractional_no_gap p.shape h p.gap

omit [Nonempty A] in
theorem real_points (d : D = 1) : ∀ z ∈ K, z.im = 0 := by
  obtain ⟨E,_,incl,_⟩ := p.axis d
  intro z hz
  obtain ⟨x,_,rfl⟩ := incl hz
  exact Complex.ofReal_im _

end Normal

theorem Centered.normalize (C : Centered F K D) (N : ℕ) :
    ∃ I V, ∃ n ≥ N, ∃ pos : 0 < n, ∃ u : Word A n, ∃ q : ℂ,
      Normal (blocked_family F pos) K D I V u q := by
  obtain ⟨I,V,event⟩ := nested_blocks F
  obtain ⟨M,trapped⟩ := eventually_atTop.1 event
  obtain ⟨n,big,u,q,l⟩ := C.long (N+M+1)
  have pos : 0 < n := by omega
  have c := C.core.blocked pos
  exact ⟨I,V,n,by omega,pos,u,q,trapped n (by omega) pos,l,c,C.blocked_shape l,
    C.core.blocked_gap pos C.gap,C.bounded,fun d => (C.axis d).block n,l.fixed c C.zero⟩

theorem Core.normalization (c : Core F K) (geo : Shape Ω f D) (bad : Gap F K D) (N : ℕ) :
    ∃ n ≥ N, ∃ U : Set ℂ, ∃ g : Word A n → ℂ → ℂ, ∃ G : OpenFamily U g,
      ∃ L I V i q, Normal G L D I V i q := by
  obtain ⟨U,g,G,L,C⟩ := c.centered geo bad
  obtain ⟨I,V,n,hn,pos,u,q,p⟩ := C.normalize N
  exact ⟨n,hn,U,_,blocked_family G pos,L,I,V,u,q,p⟩


end CutOverlaps.History.Sets
