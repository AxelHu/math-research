import SharpChain.BudgetGraph

/-! A maximal augmented slice forces forty points of the two original
slices and two distinct old interior anchors, even for a non-full chain. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {α : Type*} [PartialOrder α] {K V S : Finset α} {r : α → ℕ}
    {w : α → ℝ} {i d : ℕ} {a b : ℝ}

omit [PartialOrder α] in
def CoversInterior (S K V : Finset α) (r : α → ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ K ∪ V, 1 ≤ r x → r x < d → x ∈ S

theorem plane_support (W : ∀ x ∈ V, Window K x) (hK : LinearSet K) (hr : RectRank r)
    (hc : CoversInterior S K V r d) (hd : ∀ x, r x ≤ d)
    (hi : 1 ≤ i) (hi' : i+1 < d)
    (hn : cut V r w i a = 20) (hm : cut V r w (i+1) b = 20)
    (he : edgeCount (augment (sliceEdge V r w i a b)
      (sliceLow V r w i a b W) (sliceHigh V r w i a b W)) = 105) :
    42 ≤ S.card := by
  obtain ⟨⟨x,y,hxy,hl⟩,⟨u,v,huv,hu⟩⟩ := light_edge
    (threshold_augmentation W hK hr i a b w).1
    (by rw [Fintype.card_coe]; exact hn) (by rw [Fintype.card_coe]; exact hm) he
  let p := (W x.val (slice_spec x).1).hi
  let q := (W v.val (slice_spec v).1).lo
  have hp : p ∈ K := (W x.val (slice_spec x).1).hi_mem
  have hq : q ∈ K := (W v.val (slice_spec v).1).lo_mem
  have hpi : i < r p := by
    rw [← (slice_spec x).2.1]
    exact hr.strict (W x.val (slice_spec x).1).above
  have hqi : r q < i+1 := by
    rw [← (slice_spec v).2.1]
    exact hr.strict (W v.val (slice_spec v).1).below
  have hpd : r p < d :=
    (hr.strict (slice_low_earlier W hxy hl)).trans_le (hd _)
  have hq0 : 1 ≤ r q := Nat.succ_le_of_lt
    ((Nat.zero_le _).trans_lt (hr.strict (slice_high_later W huv hu)))
  have hne : p ≠ q := fun h => by have := congrArg r h; omega
  let A := slice V r w i a
  let B := slice V r w (i+1) b
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    have h1 := (Finset.mem_filter.mp hz).2.1
    have h2 := (Finset.mem_filter.mp hz').2.1
    omega
  have hmemb (z) (hz : z ∈ A ∪ B) : z ∈ V ∧ 1 ≤ r z ∧ r z < d := by
    rcases Finset.mem_union.mp hz with ha|hb
    · obtain ⟨hz',hr',_⟩ := Finset.mem_filter.mp ha
      exact ⟨hz',by omega,by omega⟩
    obtain ⟨hz',hr',_⟩ := Finset.mem_filter.mp hb
    exact ⟨hz',by omega,by omega⟩
  have hout (z) (hz : z ∈ K) : z ∉ A ∪ B :=
    fun hz' => (W z (hmemb z hz').1).out hz
  have hsub : insert p (insert q (A ∪ B)) ⊆ S := by
    refine Finset.insert_subset_iff.mpr ⟨hc p (Finset.mem_union_left _ hp) (by omega) hpd,
      Finset.insert_subset_iff.mpr ⟨hc q (Finset.mem_union_left _ hq) hq0 (by omega),?_⟩⟩
    intro z hz
    obtain ⟨hz',h1,h2⟩ := hmemb z hz
    exact hc z (Finset.mem_union_right _ hz') h1 h2
  have hp' : p ∉ insert q (A ∪ B) := fun h => hout p hp ((Finset.mem_insert.mp h).resolve_left hne)
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hp', Finset.card_insert_of_notMem (hout q hq),
    Finset.card_union_of_disjoint hAB, show A.card = 20 from hn,
    show B.card = 20 from hm] at hsize
  exact hsize

/-- A strict improvement of the pair coefficient for fewer than 42
interior points. This uses all local ranks, without a chain-length assumption. -/
theorem small_cut (W : ∀ x ∈ V, Window K x) (hK : LinearSet K) (hr : RectRank r)
    (hc : CoversInterior S K V r d) (hd : ∀ x, r x ≤ d)
    (hi : 1 ≤ i) (hi' : i+1 < d) (hs : S.card < 42) (a b : ℝ) (w : α → ℝ) :
    57/64 * cut V r w i a * cut V r w (i+1) b -
        min (cut V r w i a : ℝ) (cut V r w (i+1) b) ≤
      pairCut V r w i a b + (charged V r w i (upValue W r w) a b +
        charged V r w (i+1) (downValue W r w) b a) := by
  have h := threshold_augmentation W hK hr i a b w
  have h' := narrow_kernel h.1 (n := cut V r w i a) (m := cut V r w (i+1) b)
    (by simp [cut]) (by simp [cut])
    (fun hn hm he => hs.not_ge (plane_support W hK hr hc hd hi hi' hn hm he))
  rw [h.2, Nat.cast_add, Nat.cast_add] at h'
  rw [← pair_count, ← low_count W, ← high_count W]
  exact h'

end SharpChain.Profile
