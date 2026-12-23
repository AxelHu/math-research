import CutOverlaps.PlaceSelectSpliceRate
import CutOverlaps.PacketGainJoin

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

theorem Deck.total (S : Deck A) (k : ℕ) : ∑ v : Word S.A k, Line.Iid.weight S.ν v = 1 := by
  have h : (Fintype.card (Word S.A k):ℝ) ≠ 0 := by positivity
  have eq (v : Word S.A k) : Line.Iid.weight S.ν v = (Fintype.card (Word S.A k):ℝ)⁻¹ := by
    simp only [Line.Iid.weight,S.fair,Word,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,Finset.prod_const,Finset.card_univ,inv_pow]
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ h

namespace Layout
variable (s : Layout W a q μ l L)

theorem mass_total : ∑ v, s.mass v = 1 := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,W.S.total,mul_one,s.total]

theorem slice (T : Set s.Filled) (x : X) :
    q.ν.real (s.key ⁻¹' T ∩ s.target ⁻¹' {x}) =
      (∑ g ∈ (Set.toFinite T).toFinset, s.mass g) * μ x := by
  let S := (Set.toFinite T).toFinset
  let A (a : s.Filled) := s.key ⁻¹' {a}
  let B (a : s.Filled) := A a ∩ s.target ⁻¹' {x}
  have dis : Set.PairwiseDisjoint (↑S : Set s.Filled) A := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne
      ((show s.key _ = i from hi).symm.trans (show s.key _ = j from hj))
  have sub : Set.PairwiseDisjoint (↑S : Set s.Filled) B :=
    fun _ hi _ hj ne => (dis hi hj ne).mono inter_subset_left inter_subset_left
  have full : (⋃ a ∈ S, A a) = s.key ⁻¹' T := by
    ext z
    simp [A,S]
  have some' : (⋃ a ∈ S, B a) = s.key ⁻¹' T ∩ s.target ⁻¹' {x} := by
    rw [← full]
    ext z
    simp [B,A]
  rw [← some',measureReal_biUnion_finset sub (fun _ _ => (Set.toFinite _).measurableSet),Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => s.law a x

theorem target_marginal (x : X) : q.ν.real (s.target ⁻¹' {x}) = μ x := by
  have e : (Set.toFinite (univ : Set s.Filled)).toFinset = Finset.univ := by ext; simp
  simpa only [Set.preimage_univ,univ_inter,e,s.mass_total,one_mul] using s.slice univ x

theorem key_mass (total : ∑ x, μ x = 1) (T : Set s.Filled) :
    q.ν.real (s.key ⁻¹' T) = ∑ g ∈ (Set.toFinite T).toFinset, s.mass g := by
  let R := fun x : X => s.key ⁻¹' T ∩ s.target ⁻¹' {x}
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset X) : Set X) R := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne
      ((show s.target _ = i from hi.2).symm.trans (show s.target _ = j from hj.2))
  have full : (⋃ x ∈ (Finset.univ : Finset X), R x) = s.key ⁻¹' T := by
    ext y
    simp [R]
  rw [←full,measureReal_biUnion_finset dis (fun _ _ => (Set.toFinite _).measurableSet)]
  simp only [R,s.slice,←Finset.mul_sum,total,mul_one]

end Layout
end Shield

end CutOverlaps.History.Sets
