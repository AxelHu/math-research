import SharpChain.WitnessMap

/-! Realizing concatenation of allocations by an ordinal sum. -/

noncomputable section
namespace SharpChain.Profile.Witness

open scoped Classical
variable {W : ℕ → ℕ} {d e n m : ℕ} {s t : ℝ}

/-- Only positive internal points are used. The common separator has no
prescribed weight, and is omitted from both finite supports. -/
def append (U : Witness W d n s) (V : Witness (fun i => W (d+i)) e m t) :
    Witness W (d+e) (n+m) (s+t) := by
  letI : DecidableEq (joined U.carrier V.carrier) := fun a b => Classical.propDecidable (a=b)
  let f := joined.left U.carrier V.carrier
  let g := joined.right U.carrier V.carrier
  let A := U.S.map f.toEmbedding
  let B := V.S.map g.toEmbedding
  let u := joined.rank U.r V.r
  let h := joined.weight U.w V.w
  have hf (x) : u (f x) = U.r x := by
    change U.r x + V.r ⊥ = U.r x
    rw [V.low,add_zero]
  have hg (y) : u (g y) = d + V.r y := by
    change U.r ⊤ + V.r y = d + V.r y
    rw [U.high]
  have hA (z) (hz : z ∈ A) : 1 ≤ u z ∧ u z < d := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    change 1 ≤ u (f x) ∧ u (f x) < d
    rw [hf]
    exact U.inside x hx
  have hB (z) (hz : z ∈ B) : d < u z ∧ u z < d+e := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    change d < u (g y) ∧ u (g y) < d+e
    rw [hg]
    have := V.inside y hy
    omega
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun z hz hz' =>
    (hA _ hz).2.not_ge (hB _ hz').1.le
  have ho (x) (hx : x ∈ A) (y) (hy : y ∈ B) : x ≤ y := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    exact joined.left_le_right a b
  have hw (x) (_ : x ∈ U.S) : h (f x) = U.w x := joined.weight_left _ _ _
  have hv (y) (hy : y ∈ V.S) : h (g y) = V.w y := by
    apply joined.weight_right
    intro he
    have := (V.inside y hy).1
    rw [he,V.low] at this
    omega
  refine { carrier := joined U.carrier V.carrier
           r := u
           w := h
           S := A ∪ B
           strict := joined.strict U.strict V.strict
           low := ?_
           high := ?_
           inside := ?_
           nonneg := ?_
           pos := ?_
           size := ?_
           width := ?_
           cross := ?_
           outside := ?_ }
  · change U.r ⊥ + V.r ⊥ = 0
    rw [U.low,V.low]
  · change U.r ⊤ + V.r ⊤ = d+e
    rw [U.high,V.high]
  · intro x hx
    rcases Finset.mem_union.mp hx with ha|hb
    · have := hA x ha
      omega
    have := hB x hb
    omega
  · intro z
    unfold h joined.weight
    split
    · exact U.nonneg _
    exact V.nonneg _
  · intro z hz
    rcases Finset.mem_union.mp hz with ha|hb
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      exact (U.pos x hx).trans_eq (hw x hx).symm
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    exact (V.pos y hy).trans_eq (hv y hy).symm
  · rw [Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,U.size,V.size]
  · intro j hj hj'
    rcases lt_trichotomy j d with hlt|he|hgt
    · have hsub : level (A ∪ B) u j ⊆ (level U.S U.r j).map f.toEmbedding := by
        intro z hz
        obtain ⟨hz',he⟩ := mem_level.mp hz
        rcases Finset.mem_union.mp hz' with ha|hb
        · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
          exact Finset.mem_map.mpr ⟨x,mem_level.mpr ⟨hx,(hf x).symm.trans he⟩,rfl⟩
        have := hB z hb
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map]
      exact U.width j hj hlt
    · have hz : level (A ∪ B) u j = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro z hz
        obtain ⟨hz',hr⟩ := mem_level.mp hz
        rcases Finset.mem_union.mp hz' with ha|hb
        · have := hA z ha
          omega
        have := hB z hb
        omega
      rw [hz]
      exact Nat.zero_le _
    have hsub : level (A ∪ B) u j ⊆ (level V.S V.r (j-d)).map g.toEmbedding := by
      intro z hz
      obtain ⟨hz',he⟩ := mem_level.mp hz
      rcases Finset.mem_union.mp hz' with ha|hb
      · have := hA z ha
        omega
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
      have := (hg y).symm.trans he
      exact Finset.mem_map.mpr ⟨y,mem_level.mpr ⟨hy,by omega⟩,rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_map]
    have hh := V.width (j-d) (by omega) (by omega)
    rwa [show d+(j-d) = j by omega] at hh
  · exact (ordered_cross hd ho h).trans (congrArg₂ (· + ·)
      ((mapped_cross f hw).trans U.cross) ((mapped_cross g hv).trans V.cross))
  · intro T hT
    exact (add_le_add (mapped_outside f hw U.outside hT)
      (mapped_outside g hv V.outside hT)).trans_eq (split_outside hd h T).symm

end SharpChain.Profile.Witness
