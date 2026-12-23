import CutOverlaps.PlaceSelectBin
import CutOverlaps.PlaceSelectBlock

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {v : Place} {S : Set ℂ} {G D : Finset Mat}

theorem join_choices (p : ∀ X ∈ G, Signed X) (q : Fin 2 × Fin 2 → Chart v)
    (cover : ∀ X : Mat, Signed X → ∃ t, Controlled v (q t).C ((q t).reading X))
    (ready : ∀ t, ∃ d : ℕ, ∃ H : Finset Mat, (∀ h ∈ H, h ∈ positive D) ∧
      ∀ r : Sample G, r.Allowed D S →
        (∀ i ∈ r.U, Controlled v (q t).C ((q t).reading (r.X i))) → r.Wins H d) :
    Solves G D S := by
  choose d H hh run using ready
  let T := (Finset.univ : Finset (Fin 2 × Fin 2))
  refine ⟨T.card+T.sup d,T.biUnion H,?_,fun r allowed => ?_⟩
  · intro h hx
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hx
    exact hh t h ht
  obtain ⟨t,ht,V,sub,g,c⟩ := weight_class r.U T r.w
    (fun i t => Controlled v (q t).C ((q t).reading (r.X i))) Finset.univ_nonempty
    (fun i hi => by
      obtain ⟨t,h⟩ := cover _ (r.signed p i hi)
      exact ⟨t,Finset.mem_univ _,h⟩)
  have a : (r.part sub).Allowed D S :=
    fun _ h _ x _ y hit => allowed _ h _ (sub x) _ (sub y) (hit.mono sub)
  have leaf := run t (r.part sub) a g
  refine Sample.Wins.lift (leaf.mono (Finset.le_sup ht) ?_)
    (c.trans (mul_le_mul_of_nonneg_right (loss_const r.n T.card) (r.part sub).pos))
  exact fun _ h => Finset.mem_biUnion.mpr ⟨t,ht,h⟩

theorem bounded (p : ∀ X ∈ G, Signed X) (good : Limited v G)
    (ih : ∀ R : ℝ, Solves G D (S ∩ {z | v z ≤ R})) : Solves G D S := by
  obtain ⟨C,c⟩ := good
  obtain ⟨d,H,h,solve⟩ := ih (2*C*C)
  refine ⟨d,H,h,fun r a => solve r ?_⟩
  intro W hw i hi j hj eq x y
  refine ⟨a W hw i hi j hj eq x y, ?_⟩
  exact mag_le.mp (mag_prod (((r.signed p j hj).inverse_size v).trans_le
    (c _ (r.short j hj).word)) (c _ (r.short i hi).word)) x y

end CutOverlaps.PlaceSelect
