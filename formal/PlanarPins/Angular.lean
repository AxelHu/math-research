import PlanarPins.Flow

/-! One fixed pin cell along a segment. Only individual child counts enter the angular budget. -/

noncomputable section
open Set Filter SharpProfiles SpreadProjections PinnedProfiles PairedEntropy IrregularPins Real
open scoped Classical

namespace PlanarPins


variable {Ω F I A B C : Type*} [Fintype Ω] [Fintype F] [Fintype I]
    [Fintype A] [Fintype B] [Fintype C] (Q : Law Ω)

omit [Fintype F] [Fintype A] in
theorem joined_increment (G : Ω → F) {Y Z : Ω → A} (h : Refines Y Z) :
    givenH Q (bundle G Y) Z = givenH Q G Z - givenH Q G Y := by
  linarith only [givenH_add Q G h]

theorem anchored_increment (G : Ω → F) (W : Ω → C) {Y Z : Ω → A} {V : Ω → B}
    (hy : Refines Y Z) (hv : Refines V W) :
    givenH Q (bundle G W) Z - givenH Q (bundle G W) Y ≤
      givenH Q (history G Y V) Z := by
  rw [←joined_increment Q (bundle G W) hy]
  have hr : Refines (history G Y V) (bundle (bundle G W) Y) :=
    pair_ref (pair_ref ((first_ref _ _).trans (first_ref _ _)) (second_ref _ _))
      (hv.trans ((second_ref _ _).trans (first_ref _ _)))
  exact conditioning Q hr _

theorem segment {G : Ω → F} {X : ℕ → Ω → I} {Y : ℕ → Ω → A}
    {V : ℕ → Ω → B} {J : ℕ} {l c : ℝ} {S T bad : ℕ → Ω → Prop}
    (D : Row Q J 1 l c G X Y V S T bad) (W : Ω → C)
    (hv : ∀ i < J, Refines (V i) W) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    increase Q (X J) (X 0) + givenH Q (bundle G W) (Y J) - givenH Q (bundle G W) (Y 0) ≤
      rowCost Q J 1 l c S T bad := by
  have h (i) (hi : i ∈ Finset.range J) :
      increase Q (X (i+1)) (X i) +
      (givenH Q (bundle G W) (Y (i+1)) - givenH Q (bundle G W) (Y i)) ≤
        toll Q (S i) (T i) (bad i) 1 l c := by
    have hi' := Finset.mem_range.mp hi
    have ht := ((D.chart i hi').bounds zero_le_one hl hc).2
    rw [givenH_eq Q (D.spatial i hi')] at ht
    exact (add_le_add le_rfl
      (anchored_increment Q G W (D.angular i hi') (hv i hi'))).trans ht
  have he := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,reversed_sum,
    Finset.sum_range_sub (fun i => givenH Q (bundle G W) (Y i))] at he
  rw [add_sub_assoc]
  exact he

end PlanarPins
