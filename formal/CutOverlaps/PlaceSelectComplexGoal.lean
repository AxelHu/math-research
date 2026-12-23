import CutOverlaps.PlaceSelectComplexSchedule
import CutOverlaps.PlaceSelectLeaf

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {G D : Finset Mat} {S : Set ℂ} {k l m n : ℕ}

def Outcome (r : Sample G) (m k : ℕ) : Prop :=
  ∃ V ⊆ r.U, r.area ≤ loss r.n k * (∑ i ∈ V, r.w i) ∧ ∀ n ≥ m,
    ∃ h ∈ Layer G n, Free r.X V h ∧ (2 ≤ V.card →
      ∃ i j : ↥V, ((r.X i*h).trace^2).im ≠ 0 ∧ Independent (r.X i*h) (r.X j*h))

def Program (G D : Finset Mat) (S : Set ℂ) : Prop :=
  ∃ m k : ℕ, ∀ r : Sample G, r.Allowed D S → Outcome r m k

theorem Outcome.mono {r : Sample G} (h : Outcome r m k) (mn : m ≤ n) (kl : k ≤ l) :
    Outcome r n l := by
  obtain ⟨V,e,w,g⟩ := h
  exact ⟨V,e,w.trans (mul_le_mul_of_nonneg_right (loss_mono _ kl)
    (Finset.sum_nonneg fun _ a => r.nonneg _ (e a))),fun n hn => g n (mn.trans hn)⟩

theorem Outcome.lift {r : Sample G} {U : Finset r.I} {e : U ⊆ r.U}
    (h : Outcome (r.part e) m k) (a : r.area ≤ loss r.n l * (r.part e).area) :
    Outcome r m (l+k) := by
  obtain ⟨V,s,b,f⟩ := h
  refine ⟨V,Finset.Subset.trans s e,?_,f⟩
  rw [loss_add,mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (loss_nonneg _ _))

theorem Rich.member {E : Set Mat} (h : Rich E) : E.Nonempty := by
  obtain ⟨W,w,_⟩ := h 1 (by simp) _ _ (entry_ne 0 0) (entry_ne 0 0)
  exact ⟨W,w⟩

theorem finish (r : Sample G) (u : ∀ X ∈ G, Signed X) {V : Finset r.I} (sub : V ⊆ r.U)
    (first : ∀ h ∈ positive D, First r.X V h)
    (h : Rich ((↑(positive D) : Set Mat) ∩ ↑(Layer G n))) :
    ∃ w ∈ Layer G n, Free r.X V w ∧
      (2 ≤ V.card → ∃ i j : ↥V, ((r.X i*w).trace^2).im ≠ 0 ∧
        Independent (r.X i*w) (r.X j*w)) := by
  obtain ⟨W,z⟩ := h.member
  have valid (w : Mat) (hw : w ∈ Layer G n) := (Signed.word u (read_layer hw).word)
  have free (w : Mat) (a : w ∈ positive D) (b : w ∈ Layer G n) :=
    (first w a).free (fun _ hi => r.signed u _ (sub hi)) (valid _ b)
  by_cases big : 2 ≤ V.card
  · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp big
    have nc : r.X i*W*(r.X j*W) ≠ r.X j*W*(r.X i*W) := by
      intro e
      exact ne (first W z.1 i hi j hj ⟨_,tail_mem hj,_,tail_mem hi,.inl e⟩)
    obtain ⟨w,hw,a,b⟩ := h.connector (fun _ hw => valid _ hw.2)
      (r.signed u _ (sub hi)).ne (r.signed u _ (sub hj)).ne nc
    exact ⟨w,hw.2,free _ hw.1 hw.2,fun _ => ⟨⟨i,hi⟩,⟨j,hj⟩,a,b⟩⟩
  exact ⟨W,z.2,free _ z.1 z.2,fun a => (big a).elim⟩

theorem by_finite (p : ∀ X ∈ G, Signed X) (u : ∀ X ∈ D, Signed X)
    (f : Frame D) (s : Schedule G D) (hS : S.Finite) : Program G D S := by
  let k := (supported_ratios hS).toFinset.card
  obtain ⟨m,windows⟩ := eventually_atTop.mp (s.long u)
  obtain ⟨H,h⟩ := f.nonempty
  refine ⟨m,k,fun r a => ?_⟩
  have refl (i) (_ : i ∈ r.U) : r.Meets D i i :=
    ⟨H,Subsemigroup.subset_closure h, Hit.refl _ _ _ _⟩
  have sym (i j) (e : r.Meets D i j) : r.Meets D j i := by
    obtain ⟨z,hz,x⟩ := e
    exact ⟨z,hz,x.symm⟩
  obtain ⟨V,sub,w,clean⟩ := greedy (r.Meets D) r.w k r.U r.nonneg refl sym (r.degree p a hS)
  refine ⟨V,sub,w.trans (mul_le_mul_of_nonneg_right (loss_const _ k)
    (Finset.sum_nonneg fun _ hu => r.nonneg _ (sub hu))),fun n hn => ?_⟩
  apply finish r p sub _ (windows n hn)
  intro z hz i hi j hj hit
  exact (clean j hj i hi ⟨z,hz,hit.mono sub⟩).symm

end Twist

end CutOverlaps.PlaceSelect
