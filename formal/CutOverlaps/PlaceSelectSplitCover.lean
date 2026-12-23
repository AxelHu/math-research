import CutOverlaps.PlaceSelectSplitLists
import CutOverlaps.PlaceSelectSplitCut
import CutOverlaps.PlaceSelectSplitPower

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

open Angles

def Cover (d : Disks.Ground F K D I V i r) (S : Set K) (u v : ℕ) (B : ℝ) :=
  ∀ P : List A, ↑(u+reach d:ℕ) ≤ loss φ I P →
    ∃ J : Finset (Set K), (J.card:ℝ) ≤ B ∧
      (∀ E ∈ J, Narrow E ((v:ℝ)-1)) ∧ ∀ z, act d.base.core P z ∈ S →
        ∃ E ∈ J, act d.base.core P z ∈ E

variable {u v : ℕ} {S : Set K}

theorem Narrow.cover (d : Disks.Ground F K D I V i r) (h : Narrow S ((v:ℝ)-1)) :
    Cover d S u v 1 := by
  intro P _
  exact ⟨{S},by simp,by simpa using h,fun z hz => ⟨S,Finset.mem_singleton_self _,hz⟩⟩

theorem heavy_cover (d : Disks.Ground F K D I V i r) (ν : Measure K) [IsProbabilityMeasure ν]
    (u v : ℕ) (t : ℝ) :
    Cover d (heavy ν (bins K v) (bins K u) t) u v (9*(2:ℝ)^t) := by
  intro P depth
  let O : K := ⟨0,d.base.zero⟩
  let y : ℂ := act d.base.core P O
  let region (x : ℝ) := Finset.Icc (digit u 0 x - 1) (digit u 0 x + 1)
  let B := region y.re ×ˢ region y.im
  let J := fun k => children ν (bins K v) t (fibre K u k)
  have near (x : K) : ‖(act d.base.core P x:ℂ) - y‖ ≤ period u := by
    rw [←dist_eq_norm]
    exact span d P (interior_subset (d.base.sub x.property)) d.origin depth
  have num (x : ℝ) : (region x).card = 3 := by
    unfold region
    rw [Int.card_Icc]
    omega
  have mem {x w : ℝ} (h : |x - w| ≤ period u) : digit u 0 x ∈ region w := by
    have lo : digit u 0 w ≤ digit u 0 x + 1 := neighbor_le
      (by rw [abs_sub_comm]; exact h)
    exact Finset.mem_Icc.mpr ⟨by omega,neighbor_le h⟩
  refine ⟨B.biUnion J,?_,?_,?_⟩
  · have cap (k : ℤ × ℤ) : ((J k).card:ℝ) ≤ (2:ℝ)^t := by
      have h := child_count ν (bins K v) t (fibre K u k) (fibre_meas K u k)
      rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),←div_eq_mul_inv,
        div_le_one (by positivity)] at h
      exact h
    refine (Nat.cast_le.mpr (Finset.card_biUnion_le (s := B) (t := J))).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun i _ => cap i)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    norm_num [B,num]
  · intro E hE
    obtain ⟨i,_,inJ⟩ := Finset.mem_biUnion.mp hE
    have part := (Finset.mem_filter.mp inJ).1
    intro x hx y hy
    have eq := (bins_eq d.base.core.compact v x y).mp
      (by rw [(bins K v).eq_of_mem part hx]; exact hy)
    rw [Subtype.dist_eq]
    exact (Lens.square_close eq.symm).trans_eq (by
      simpa only [pow_one,Nat.cast_one] using (tolerance_cost 1 (v:ℝ)))
  intro z hz
  have ok : Lens.square u (act d.base.core P z) ∈ B := Finset.mem_product.mpr
    ⟨mem ((Complex.abs_re_le_norm _).trans (near z)),
      mem ((Complex.abs_im_le_norm _).trans (near z))⟩
  have eq : fibre K u (Lens.square u (act d.base.core P z)) =
      (bins K u).atPoint (act d.base.core P z) :=
    Set.ext fun w => (bins_eq d.base.core.compact _ _ _).symm
  exact ⟨(bins K v).atPoint (act d.base.core P z),Finset.mem_biUnion.mpr
    ⟨_,ok,by unfold J; rw [eq]; exact heavy_child hz⟩,(bins K v).mem _⟩

theorem Tape.cover (h : Tape d n a k c T) (P : List A)
    (μ : Measure K) [IsProbabilityMeasure μ] (cov : Cover d S u v b)
    (depth : ↑(u+reach d:ℕ) ≤ loss φ I P) (enough : l ≤ k) (room : fee d P + l*n+c < (v:ℝ)-1) :
    T (fun V => μ.real (act d.base.core (P ++ V) ⁻¹' S)) ≤ b * tolerance (l*a) := by
  obtain ⟨J,size,narrow,keep⟩ := cov P depth
  let f := fun (E : Set K) (U : List A) => μ.real (act d.base.core U ⁻¹' E)
  have cap (E : Set K) (U : List A) : f E U ≤ 1 :=
    (measureReal_mono (μ := μ) (subset_univ _)).trans_eq probReal_univ
  have miss (E : Set K) (U : List A) (out : ¬ hits d.base.core U E) : f E U ≤ 0 := by
    have empty : act d.base.core U ⁻¹' E = ∅ := Set.eq_empty_of_forall_notMem (fun x hx => out ⟨x,hx⟩)
    dsimp only [f]
    rw [empty,measureReal_empty]
  have sub (V : List A) : μ.real (act d.base.core (P ++ V) ⁻¹' S) ≤
      ∑ E ∈ J, f E (P ++ V) := by
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le J
      (fun E => act d.base.core (P ++ V) ⁻¹' E))
    intro x hx
    rw [act_append] at hx ⊢
    obtain ⟨E,inJ,hit⟩ := keep (act d.base.core V x) hx
    exact Set.mem_iUnion₂.mpr ⟨E,inJ,hit⟩
  refine (h.mono sub).trans ?_
  rw [h.sum J (fun E V => f E (P ++ V))]
  refine (Finset.sum_le_sum (fun E hE =>
    h.window P (narrow E hE) (cap E) (miss E) enough room)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size (tolerance_pos _).le

end Split

end CutOverlaps.History.Sets
