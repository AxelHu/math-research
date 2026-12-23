import CutOverlaps.PlaceSelectStep
import CutOverlaps.PlaceSelectFour
import CutOverlaps.PlaceSelectShrink
import CutOverlaps.PlaceSelectPad

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {D : Finset Mat} {v : Place} {g : Prox v D}

theorem Prox.Mount.pass (r : g.Mount) (ok : ∀ Y ∈ D, Signed Y) (d : Frame D)
    (ij : Fin 2 × Fin 2) :
    ∃ E : Finset Mat, Step D E ∧ ∀ W ∈ positive E, (r.chart ok ij).transmits W := by
  let q := r.chart ok ij
  obtain ⟨Z,z,hz⟩ := g.pad d ok
  have goods : ∀ᶠ n : ℕ in atTop, ∀ Y ∈ insert (1:Mat) D,
      Focus v q.C (g.coords (g.G^n * (Y*Z) * g.G^n)) := by
    rw [eventually_all_finset]
    exact fun Y hy => g.shrinking _ (hz Y hy) q.C
  obtain ⟨n,hn,t⟩ := ((eventually_ge_atTop 1).and goods).exists
  let A := r.post ij.2 * g.G^n
  let B := Z * g.G^n * r.pre ij.1
  have gg : g.G^n ∈ positive D := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_one]
    exact move_right g.g (pow_mem (pos_word g.g) _)
  have a : A ∈ positive D := move_left (r.post_word _) gg
  have b : B ∈ words D := mul_mem (mul_mem z (pos_word gg)) (r.pre_word _)
  refine ⟨_, Step.moved d ok a b,fun W hw => q.all ?_ hw⟩
  intro V hv
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hv
  apply q.transmits_focus
  change Focus v q.C ((r.post ij.2*g.P)⁻¹*(A*Y*B)*(g.P⁻¹*r.pre ij.1)⁻¹)
  have pn := (Signed.word ok (r.post_word ij.2)).ne
  have un := (Signed.word ok (r.pre_word ij.1)).ne
  simpa only [A,B,coords,Matrix.mul_inv_rev,adj_adj g.p,mul_assoc,coadj_assoc un,
    adj_assoc pn] using t Y hy

theorem reduce_place (v : Place) (D : Finset Mat) (u : ∀ Y ∈ D, Signed Y)
    (f : Frame D) (bad : ¬ Limited v D) :
    ∃ q : Fin 2 × Fin 2 → Chart v,
      (∀ X : Mat, Signed X → ∃ t, Controlled v (q t).C ((q t).reading X)) ∧
      ∀ t, ∃ E : Finset Mat, Step D E ∧ ∀ h ∈ positive E, (q t).transmits h := by
  obtain ⟨g⟩ := f.prox u bad
  obtain ⟨r⟩ := g.mount u f
  exact ⟨r.chart u, r.choose u, r.pass u f⟩

end CutOverlaps.PlaceSelect
