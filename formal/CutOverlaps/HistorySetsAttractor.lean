import CutOverlaps.HistorySetsCoding

/-! Compactness and the fixed-set equation at every length.
The same argument puts the attractor of a subsystem in any
nonempty closed forward invariant set. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Finite A] (F : OpenFamily Ω f) (ho : o ∈ Ω)

include F ho

theorem continuous_code [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (codingPoint f o) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨e,small,close⟩ := shrinking F
  obtain ⟨n,hn,low⟩ := ((eventually_gt_atTop 0).and
    (small.eventually (gt_mem_nhds he))).exists
  have cont : Continuous (block 0 n : Path A → Word A n) :=
    continuous_pi fun i => continuous_apply _
  have nb : ∀ᶠ v in 𝓝 w, block 0 n v = block 0 n w :=
    cont.continuousAt (isOpen_discrete {block 0 n w} |>.mem_nhds (mem_singleton _))
  filter_upwards [nb] with v hv
  have bd := close n hn v _ (inside F ho (mem_range_self (shift n v)))
    _ (inside F ho (mem_range_self (shift n w)))
  rw [initial F ho,maps_agree f n hv,initial F ho] at bd
  exact bd.trans_lt low

theorem compact : IsCompact (attractor f o) := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  exact isCompact_range (continuous_code F ho)

theorem forward (i : A) : MapsTo (f i) (attractor f o) (attractor f o) := by
  rintro _ ⟨w,rfl⟩
  let v : Path A := fun j => if j = 0 then i else w (j-1)
  have eq : codingPoint f o (shift 1 v) = codingPoint f o w := by
    apply future
    intro j hj
    simp [shift,v,show j+1 ≠ 0 by omega]
  refine ⟨v,?_⟩
  rw [←first F ho v,eq,show v 0 = i by simp [v]]

theorem invariant : attractor f o = ⋃ i, f i '' attractor f o := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact mem_iUnion.mpr ⟨w 0,_,mem_range_self _,first F ho w⟩
  · intro hx
    obtain ⟨i,_,h,rfl⟩ := mem_iUnion.mp hx
    exact forward F ho i h

theorem minimal (closed : IsClosed K) (sub : K ⊆ Ω) (live : K.Nonempty)
    (inv : ∀ i, MapsTo (f i) K K) : attractor f o ⊆ K := by
  obtain ⟨x,hx⟩ := live
  rintro _ ⟨w,rfl⟩
  rw [independent F ho (sub hx) w]
  exact closed.mem_of_tendsto (converges F (sub hx) w)
    (Eventually.of_forall fun n => compose_invariant inv n w hx)

omit [Finite A] F ho in
theorem nonempty [Nonempty A] (f : A → ℂ → ℂ) (o : ℂ) :
    (attractor f o).Nonempty :=
  Set.range_nonempty _

end CutOverlaps.History.Sets
