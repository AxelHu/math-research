import CutOverlaps.HistoryTailCut

/-! Uniform cardinal estimates for a target after revealing any
prefix that contracts to the coarse mesh. The lists need not have
been constructed from the stationary law of the packet. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {s : ℕ} {T R : Test G}

open Angles

def Cover (S : Set unitInterval) (u v : ℕ) (B : ℝ) :=
  ∀ P : Piece G, u ≤ P.cost →
    ∃ J : Finset (Set unitInterval), (J.card:ℝ) ≤ B ∧
      (∀ E ∈ J, Narrow E v) ∧ ∀ z, P.act z ∈ S → ∃ E ∈ J, P.act z ∈ E

variable {u v : ℕ} {S : Set unitInterval}

theorem Narrow.cover (G : Generators σ) (h : Narrow S v) :
    Cover (G := G) S u v 1 := by
  intro P _
  exact ⟨{S},by simp,by simpa using h,fun z hz => ⟨S,Finset.mem_singleton_self _,hz⟩⟩

theorem heavy_cover (G : Generators σ) (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    (u v : ℕ) (t : ℝ) :
    Cover (G := G) (heavy ν (bins v) (bins u) t) u v (3*(2:ℝ)^t) := by
  intro P depth
  let i := digit u 0 (P.act 0)
  let I := Finset.Icc (i-1) (i+1)
  let J := fun k => children ν (bins v) t (fibre u k)
  have near (x : unitInterval) : |(P.act x:ℝ) - (P.act 0:ℝ)| ≤ period u := by
    rw [←Real.dist_eq,←Subtype.dist_eq]
    exact (span P x 0).trans (tolerance_anti depth)
  have num : I.card = 3 := by
    unfold I
    rw [Int.card_Icc]
    omega
  refine ⟨I.biUnion J,?_,?_,?_⟩
  · have cap (k : ℤ) : ((J k).card:ℝ) ≤ (2:ℝ)^t := by
      have h := child_count ν (bins v) t (fibre u k) (fibre_meas u k)
      rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),←div_eq_mul_inv,
        div_le_one (by positivity)] at h
      exact h
    refine (Nat.cast_le.mpr (Finset.card_biUnion_le (s := I) (t := J))).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun i _ => cap i)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,num]
    norm_num
  · intro E hE
    obtain ⟨i,_,inJ⟩ := Finset.mem_biUnion.mp hE
    have part := (Finset.mem_filter.mp inJ).1
    intro x hx y hy
    apply bin_dist
    rw [(bins v).eq_of_mem part hx]
    exact hy
  intro z hz
  have ok : digit u 0 (P.act z) ∈ I := by
    have lo : i ≤ digit u 0 (P.act z) + 1 := neighbor_le
      (by rw [abs_sub_comm]; exact near z)
    have hi : digit u 0 (P.act z) ≤ i + 1 := neighbor_le (near z)
    exact Finset.mem_Icc.mpr ⟨by omega,hi⟩
  have eq : fibre u (digit u 0 (P.act z)) = (bins u).atPoint (P.act z) :=
    Set.ext fun y => (bins_eq _ _ _).symm
  exact ⟨(bins v).atPoint (P.act z),Finset.mem_biUnion.mpr
    ⟨_,ok,by unfold J; rw [eq]; exact heavy_child hz⟩,(bins v).mem _⟩

theorem Tape.cover (h : Tape D n a k c T) (P : Piece G)
    (μ : Measure unitInterval) [IsProbabilityMeasure μ] (cov : Cover (G := G) S u v b)
    (depth : u ≤ P.cost) (enough : l ≤ k) (room : charge D P + l*n+c < v) :
    T (fun V => μ.real ((P.join V).act ⁻¹' S)) ≤ b * tolerance (l*a) := by
  obtain ⟨J,size,narrow,keep⟩ := cov P depth
  let f := fun (E : Set unitInterval) (U : Piece G) => μ.real (U.act ⁻¹' E)
  have cap (E : Set unitInterval) (U : Piece G) : f E U ≤ 1 :=
    (measureReal_mono (μ := μ) (subset_univ _)).trans_eq probReal_univ
  have miss (E : Set unitInterval) (U : Piece G) (out : ¬ hits U E) : f E U ≤ 0 := by
    have empty : U.act ⁻¹' E = ∅ := Set.eq_empty_of_forall_notMem (fun x hx => out ⟨x,hx⟩)
    dsimp only [f]
    rw [empty,measureReal_empty]
  have sub (V : Piece G) : μ.real ((P.join V).act ⁻¹' S) ≤
      ∑ E ∈ J, f E (P.join V) := by
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le J
      (fun E => (P.join V).act ⁻¹' E))
    intro x hx
    obtain ⟨E,inJ,hit⟩ := keep (V.act x) hx
    exact Set.mem_iUnion₂.mpr ⟨E,inJ,hit⟩
  refine (h.mono sub).trans ?_
  rw [h.sum J (fun E V => f E (P.join V))]
  refine (Finset.sum_le_sum (fun E hE =>
    h.window P (narrow E hE) (cap E) (miss E) enough room)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size (tolerance_pos _).le

end CutOverlaps.History.Tail
