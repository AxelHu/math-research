module
public import CommutingLifts.CommonGraphsMissing

/-!
# Counting the complete bipartite restrictions with just one missing edge
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} [LinearOrder V] {G : Net V}
variable {s t : Finset V} {u v w : V} {k : ℕ}

theorem without_const {U T : Finset V} (hd : Disjoint U T) :
    (U ∪ T) \ T = U := by
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,Finset.disjoint_left.mp hd h⟩⟩

theorem marked_injective {W R A : Finset V} {x y : V} (hw : W ⊆ A)
    (hr : R ⊆ A) (hx : x ∉ A) (hy : y ∉ A) (he : insert x W = insert y R) :
    W = R ∧ x = y := by
  have hx' : x ∈ insert y R := by rw [← he];simp
  have he' : x = y := (mem_insert.mp hx').resolve_right (fun e => hx (hr e))
  subst y
  have ee := congrArg (fun z : Finset V => z.erase x) he
  simpa only [erase_insert (show x ∉ W from fun e => hx (hw e)),
    erase_insert (show x ∉ R from fun e => hy (hr e)),and_true,eq_self] using ee

namespace Two
variable {a b : V}

theorem almost (p : G.Two s a b) {j : ℕ} (hj : 2 ≤ j) :
    G.freq s (j+3) (2*j+1) =
      (G.nb s a ∩ G.nb s b).card.choose j *
        (privateLeaves (G.nb s a) (G.nb s b)).card := by
  let A := G.nb s a
  let B := G.nb s b
  let L := A ∩ B
  let M := privateLeaves A B
  let T : Finset V := {a,b}
  let D := (L.powersetCard j) ×ˢ M
  have hc : T.card=2 := card_pair p.ne
  have hsub : L ⊆ s := inter_subset_left.trans G.nb_sub
  have hdis : Disjoint L T := by
    rw [show L = G.common s {a,b} from (common_eq _ _ _ _).symm]
    exact G.common_apart _ _
  have hoff {v : V} {W : Finset V} (hw : W ⊆ L) (hv : v ∈ M) :
      Disjoint (insert v W) T := by
    rw [Finset.disjoint_left]
    intro i hi
    rcases mem_insert.mp hi with rfl|hm
    · exact (p.private_out hv).2
    exact Finset.disjoint_left.mp hdis (hw hm)
  suffices D.card = (G.blocks s (j+3) (2*j+1)).card by
    rw [← show D.card = L.card.choose j * M.card by simp [D],freq]
    exact this.symm
  refine card_bij (fun z _ => insert z.2 z.1 ∪ T) ?_ ?_ ?_
  · rintro ⟨W,v⟩ hz
    obtain ⟨hw,hv⟩ := mem_product.mp hz
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp hw
    have hv' : v ∉ W := fun e => (private_iff.mp hv).2 (hs e)
    have hd := hoff hs hv
    have hu : insert v W ⊆ s := insert_subset (p.private_out hv).1 (hs.trans hsub)
    have he := card_insert_of_notMem hv'
    refine in_blocks.mpr ⟨union_subset hu p.basis.sub,?_,?_⟩
    · dsimp
      rw [card_union_of_disjoint hd,he,hn,hc]
    dsimp
    rw [p.on_both (union_subset hu p.basis.sub) subset_union_right,without_const hd]
    have ht := (one_short A B (insert v W)).mpr ⟨v,mem_insert_self _ _,hv,
      by rw [erase_insert hv'];exact hs⟩
    rw [he,hn] at ht
    change (A ∩ insert v W).card + (B ∩ insert v W).card = 2*j+1
    omega
  · rintro ⟨W,v⟩ hw ⟨R,u⟩ hr he
    obtain ⟨hw,hv⟩ := mem_product.mp hw
    obtain ⟨hr,hu⟩ := mem_product.mp hr
    have hw' := (mem_powersetCard.mp hw).1
    have hr' := (mem_powersetCard.mp hr).1
    have he' := congrArg (fun z => z \ T) he
    dsimp only at he'
    rw [without_const (hoff hw' hv),without_const (hoff hr' hu)] at he'
    obtain ⟨rfl,rfl⟩ := marked_injective hw' hr'
      (private_iff.mp hv).2 (private_iff.mp hu).2 he'
    rfl
  intro U hU
  obtain ⟨hs,hn,he⟩ := in_blocks.mp hU
  have ht : T ⊆ U := p.high hj hs hn he
  have hsize : (U \ T).card=j+1 := by rw [card_sdiff_of_subset ht,hc,hn];omega
  rw [p.on_both hs ht] at he
  have z : (A ∩ (U \ T)).card + (B ∩ (U \ T)).card + 1 = 2 * (U \ T).card := by
    rw [he,hsize];omega
  obtain ⟨v,hv,hv',ha⟩ := (one_short _ _ _).mp z
  refine ⟨((U \ T).erase v,v),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨ha,?_⟩,hv'⟩,?_⟩
  · have := card_erase_add_one hv
    dsimp
    omega
  dsimp
  rw [insert_erase hv,sdiff_union_of_subset ht]

end Two

end Net

end CommonGraphs

end
end CommutingLifts
