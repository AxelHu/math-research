import CutOverlaps.HistorySetsLevel

/-! Coding on the unblocked domain. Every nonempty word brings
the whole domain to bounded diameter and every point has the
same limiting address, even on an unbounded domain. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


def attractor (f : A → ℂ → ℂ) (o : ℂ) := range (codingPoint f o)

theorem future (w v : Path A) (agree : ∀ i, 0 ≤ i → w i = v i) :
    codingPoint f o w = codingPoint f o v := by
  unfold codingPoint
  congr 1
  funext n
  have eq : block 0 n w = block 0 n v := by
    funext i
    exact agree (0+(i.val:ℤ)) (by omega)
  rw [maps_agree f n eq]

variable [Finite A] (F : OpenFamily Ω f) (ho : o ∈ Ω)

include F in
theorem shrinking : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 0 < n →
    ∀ w : Path A, ∀ x ∈ Ω, ∀ y ∈ Ω, dist (composeMaps f n w x) (composeMaps f n w y) ≤ e n := by
  obtain ⟨q,hq,q1,C,_,diameter⟩ := open_diameter F
  refine ⟨fun n => C * q^n,?_,?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le q1).const_mul C
  intro n hn w x hx y hy
  rw [composed_word]
  simpa only [List.length_ofFn] using diameter (List.ofFn (block 0 n w))
    (positive_list hn) x hx y hy

include F ho

theorem converges (w : Path A) :
    Tendsto (fun n => composeMaps f n w o) atTop (𝓝 (codingPoint f o w)) := by
  obtain ⟨e,small,close⟩ := shrinking F
  have cauchy : CauchySeq (fun n => composeMaps f n w o) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε pos
    obtain ⟨n,hn,low⟩ := ((eventually_gt_atTop 0).and
      (small.eventually (gt_mem_nhds pos))).exists
    refine ⟨n,?_⟩
    intro k hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [compose_add,Function.comp_apply]
    exact (close n hn w _ (compose_invariant (fun i => (F.letter i).maps) m
      (shift n w) ho) _ ho).trans_lt low
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete cauchy
  rwa [codingPoint,hz.limUnder_eq]

theorem independent {x : ℂ} (hx : x ∈ Ω) (w : Path A) : codingPoint f o w = codingPoint f x w := by
  obtain ⟨e,small,close⟩ := shrinking F
  apply dist_le_zero.mp
  refine le_of_tendsto_of_tendsto ((converges F ho w).dist (converges F hx w)) small ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact close n hn w o ho x hx

theorem inside : attractor f o ⊆ Ω := by
  rintro _ ⟨w,rfl⟩
  apply (F.letter (w 0)).inner
  apply isClosed_closure.mem_of_tendsto ((converges F ho w).comp (tendsto_add_atTop_nat 1))
  filter_upwards with n
  change composeMaps f (n+1) w o ∈ closure _
  rw [compose_first,Function.comp_apply]
  exact subset_closure (mem_image_of_mem _
    (compose_invariant (fun i => (F.letter i).maps) n (shift 1 w) ho))

theorem initial (n : ℕ) (w : Path A) :
    composeMaps f n w (codingPoint f o (shift n w)) = codingPoint f o w := by
  have cont : ContinuousAt (composeMaps f n w) (codingPoint f o (shift n w)) := by
    rw [composed_word]
    exact (F.hol _ _ (inside F ho (mem_range_self _))).continuousAt
  refine tendsto_nhds_unique (cont.tendsto.comp (converges F ho (shift n w))) ?_
  apply ((converges F ho w).comp (tendsto_add_atTop_nat n)).congr'
  filter_upwards with m
  simp only [Function.comp_apply]
  rw [Nat.add_comm,compose_add,Function.comp_apply]

theorem first (w : Path A) : f (w 0) (codingPoint f o (shift 1 w)) = codingPoint f o w := by
  simpa only [composeMaps,Nat.cast_zero,Nat.cast_one,Function.id_comp] using initial F ho 1 w

end CutOverlaps.History.Sets
