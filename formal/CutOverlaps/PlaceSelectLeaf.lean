import CutOverlaps.PlaceSelectGreedy
import CutOverlaps.PlaceSelectPlan

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {G D : Finset Mat} {S : Set ℂ}

theorem Frame.nonempty (d : Frame D) : D.Nonempty := by
  obtain ⟨X,h,_⟩ := d (fun _ => entry 0 0) (fun _ => entry_ne _ _)
  exact ⟨X,h⟩

theorem supported_ratios (hS : S.Finite) :
    {X : Mat | ∀ a b, X a b ∈ S}.Finite := by
  letI := hS.fintype
  let f (w : Fin 2 → Fin 2 → S) : Mat := of fun i j => (w i j).val
  exact (finite_range f).subset (fun X h => ⟨fun i j => ⟨X i j,h i j⟩,rfl⟩)

namespace Sample

def Meets (r : Sample G) (D : Finset Mat) (i j : r.I) : Prop :=
  ∃ h ∈ positive D, Hit r.X r.U h j i

theorem degree (r : Sample G) (p : ∀ Y ∈ G, Signed Y) (h : r.Allowed D S)
    (hS : S.Finite) (i : r.I) (hi : i ∈ r.U) :
    (r.U.filter (r.Meets D i)).card ≤ (supported_ratios hS).toFinset.card := by
  apply Finset.card_le_card_of_injOn (fun j => (r.X i)⁻¹*r.X j)
  · intro j hj
    obtain ⟨hj,z,hz,e⟩ := Finset.mem_filter.mp hj
    exact (supported_ratios hS).mem_toFinset.mpr (h z hz j hj i hi e)
  intro j hj k hk eq
  apply r.inj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1
  simpa only [coadj_assoc (r.signed p i hi).ne] using congrArg (fun Y => r.X i * Y) eq

theorem complete (r : Sample G) (p : ∀ Y ∈ G, Signed Y) (q : ∀ Y ∈ D, Signed Y)
    (d : Frame D) {V : Finset r.I} (sub : V ⊆ r.U) (k : ℕ)
    (weight : r.area ≤ loss r.n k * ∑ i ∈ V, r.w i)
    (first : ∀ h ∈ D, First r.X V h) : r.Wins D k := by
  obtain ⟨H,hH⟩ := d.nonempty
  have chosen : ∃ h ∈ D, 2 ≤ V.card →
      ∃ i j : ↥V, Independent (r.X i*h) (r.X j*h) := by
    by_cases big : 2 ≤ V.card
    · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp big
      have nc : r.X i*H*(r.X j*H) ≠ r.X j*H*(r.X i*H) := by
        intro e
        exact ne (first H hH i hi j hj ⟨_,tail_mem hj,_,tail_mem hi,.inl e⟩)
      obtain ⟨h,hh,e⟩ := d.connector q (r.signed p _ (sub hi)).ne
        (r.signed p _ (sub hj)).ne nc
      exact ⟨h,hh,fun _ => ⟨⟨i,hi⟩,⟨j,hj⟩,e⟩⟩
    exact ⟨H,hH,fun z => (big z).elim⟩
  obtain ⟨h,hh,i⟩ := chosen
  exact ⟨V,sub,h,hh,weight,(first h hh).free (fun _ x => r.signed p _ (sub x)) (q h hh),i⟩

end Sample

theorem solve_finite (p : ∀ Y ∈ G, Signed Y) (q : ∀ Y ∈ D, Signed Y) (d : Frame D)
    (hS : S.Finite) : Solves G D S := by
  let k := (supported_ratios hS).toFinset.card
  refine ⟨k,D,fun _ h => Subsemigroup.subset_closure h,fun r a => ?_⟩
  obtain ⟨H,h⟩ := d.nonempty
  have refl (i) (_ : i ∈ r.U) : r.Meets D i i :=
    ⟨H,Subsemigroup.subset_closure h, Hit.refl _ _ _ _⟩
  have sym (i j) (e : r.Meets D i j) : r.Meets D j i := by
    obtain ⟨z,hz,x⟩ := e
    exact ⟨z,hz,x.symm⟩
  obtain ⟨V,sub,w,free⟩ := greedy (r.Meets D) r.w k r.U r.nonneg refl sym (r.degree p a hS)
  apply r.complete p q d sub k
  · exact w.trans (mul_le_mul_of_nonneg_right (loss_const r.n k)
      (Finset.sum_nonneg fun _ hu => r.nonneg _ (sub hu)))
  intro z hz i hi j hj hit
  exact (free j hj i hi ⟨_,Subsemigroup.subset_closure hz,hit.mono sub⟩).symm

end CutOverlaps.PlaceSelect
