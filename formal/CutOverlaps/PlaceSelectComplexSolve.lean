import CutOverlaps.PlaceSelectComplexTimed
import CutOverlaps.PlaceSelectComplexGoal
import CutOverlaps.PlaceSelectBin
import CutOverlaps.PlaceNarrow

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {G D : Finset Mat} {S : Set ℂ} {v : Place}

theorem branch (p : ∀ X ∈ G, Signed X)
    (q : Fin 2 × Fin 2 → Chart v)
    (cover : ∀ X : Mat, Signed X → ∃ t, Controlled v (q t).C ((q t).reading X))
    (cuts : ∀ t, ∃ E : Finset Mat, Step D E ∧ (∀ h ∈ positive E, (q t).transmits h) ∧
      Program G E (S ∩ {z | v z ≤ (q t).limit})) :
    Program G D S := by
  choose E step sends plan using cuts
  choose m d run using fun t => show ∃ m k : ℕ,
      ∀ r : Sample G, r.Allowed (E t) (S ∩ {z | v z ≤ (q t).limit}) → Outcome r m k
      from plan t
  choose M pick using fun t => (q t).bins p
  let T := (Finset.univ : Finset (Fin 2 × Fin 2))
  refine ⟨T.sup m,T.card + T.sup (fun t => M t + d t),fun r allowed => ?_⟩
  obtain ⟨t,ht,V,sub,g,c⟩ := weight_class r.U T r.w
    (fun i t => Controlled v (q t).C ((q t).reading (r.X i))) Finset.univ_nonempty
    (fun i hi => by
      obtain ⟨t,h⟩ := cover _ (r.signed p i hi)
      exact ⟨t,Finset.mem_univ _,h⟩)
  have a : (r.part sub).Allowed D S :=
    fun _ h _ x _ y hit => allowed _ h _ (sub x) _ (sub y) (hit.mono sub)
  refine Outcome.lift (e:=sub) ?_ (c.trans
    (mul_le_mul_of_nonneg_right (loss_const r.n T.card) (r.part sub).pos))
  obtain ⟨k,W,w,bins,cost⟩ := pick t (r.part sub) g
  apply Outcome.mono (k:=M t+d t) (m:=m t) _ (Finset.le_sup ht)
    (Finset.le_sup (f:=fun i => M i + d i) ht)
  refine Outcome.lift (run t ((r.part sub).part w) ?_) cost
  intro h hh i hi j hj hit x y
  refine ⟨a.part w (step t) _ hh i hi j hj hit x y, ?_⟩
  exact mag_le.mp ((q t).hit (sends t h hh) (fun i z => g i (w z))
    (fun i z => r.signed p i (sub (w z))) ((bins i hi).compare (bins j hj))
    ((bins j hj).compare (bins i hi)) hi hj hit) x y

theorem schedule_solve (p : ∀ X ∈ G, Signed X) (s : Places.Narrow S)
    (u : ∀ X ∈ D, Signed X) (d : Frame D) (c : Retains G D) (l : Schedule G D) :
    Program G D S := by
  induction s generalizing D with
  | finite h => exact by_finite p u d l h
  | @cut S v kind _ ih =>
    by_cases h : Limited v D
    · obtain ⟨K,k⟩ := c v kind h
      obtain ⟨m,n,run⟩ := ih (2*K*K) u d c l
      refine ⟨m,n,fun r a => run r ?_⟩
      intro W hw i hi j hj e x y
      exact ⟨a W hw i hi j hj e x y,mag_le.mp (mag_prod
        (((r.signed p j hj).inverse_size v).trans_le (k _ (r.short j hj).word))
        (k _ (r.short i hi).word)) x y⟩
    obtain ⟨g⟩ := d.prox u h
    obtain ⟨r⟩ := g.mount u d
    refine branch p (r.chart u) (r.choose u) ?_
    intro t
    obtain ⟨E,e,k,y⟩ := timed r u d l t
    exact ⟨E,e,y,ih _ e.signed e.frame (c.trans e.retain) k⟩

end Twist

end CutOverlaps.PlaceSelect
