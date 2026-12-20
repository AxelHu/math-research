import ConditionalPowers.OriginalReturnAlphabet

/-! Midpoint decomposition of a long neutral return. Prefixes and suffixes
can be completed on opposite sides. The two completions overlap in a
third, bounded return. This avoids a separate graph-construction argument. -/

noncomputable section
open Set
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords ResonantClocks.Resonance

theorem cut_list {A : Type} (d : A → ℝ) {B : ℝ} (hu : ∀ a, d a ≤ B)
    (w : List A) {t : ℝ} (ht : 0 < t) (hw : t ≤ (w.map d).sum) :
    ∃ p r : List A, w = p ++ r ∧ t ≤ (p.map d).sum ∧ (p.map d).sum ≤ t+B := by
  induction w generalizing t with
  | nil => simp at hw; exact (ht.not_ge hw).elim
  | cons a w ih =>
    rw [List.map_cons,List.sum_cons] at hw
    by_cases ha : t ≤ d a
    · refine ⟨[a],w,rfl,?_⟩
      simpa using And.intro ha ((hu a).trans (le_add_of_nonneg_left ht.le))
    · obtain ⟨p,r,e,h,h'⟩ := ih (sub_pos.mpr (not_le.mp ha)) (by linarith)
      refine ⟨a::p,r,by rw [e]; rfl,?_⟩
      rw [List.map_cons,List.sum_cons]
      constructor <;> linarith

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

theorem split (w : Block S) :
    ∃ p r : Words S.A, w.letters = join p r ∧ Window S.d p (w.time/2) S.up ∧
      Window S.d r (w.time/2-S.up) S.up := by
  choose p r e h h' using fun i => cut_list (S.d i) (S.d_up i)
    (w.letters i) (half_pos w.pos) ((half_le_self w.pos.le).trans_eq (w.sync i).symm)
  have he : w.letters = join p r := funext e
  have hp : Window S.d p (w.time/2) S.up := fun i => ⟨h i,h' i⟩
  refine ⟨p,r,he,hp,?_⟩
  intro i
  have hs := w.sync i
  rw [he,elapsed_join] at hs
  constructor <;> linarith [(hp i).1,(hp i).2]

variable [Nonempty S.J] {Q : Type*} [Group Q] [Finite Q]

theorem left_connector (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Words S.A, ∀ t : ℝ, 0 < t → Window S.d w t S.up →
      ∃ v : Words S.A, ∃ s : ℝ, t ≤ s ∧ s ≤ t+C ∧
        Same S.d (join v w) s ∧ χ.read (join v w) = 1 := by
  obtain ⟨C,hC,h⟩ := completion
    (fun i a => S.lo_pos.trans_le (S.d_lo i a)) hc S.up_nonneg
  obtain ⟨D,hD,g⟩ := χ.correct
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro w t ht hw
  obtain ⟨u,s,hs,hs',hu⟩ := h w t ht hw
  have hu' : Same S.d (join u w) s := by
    intro i
    rw [elapsed_join,add_comm,←elapsed_join,hu]
  obtain ⟨v,z,hz,hz',hv,he⟩ := g _ s (ht.le.trans hs) hu'
  have hv' : Same S.d v (z-s) := by
    intro i
    have e := hv i
    rw [elapsed_join,hu'] at e
    linarith
  refine ⟨join v u,z,hs.trans hz,by linarith,?_,?_⟩
  · rw [join_assoc,←sub_add_cancel z s]
    exact hv'.joined hu'
  · rw [χ.prod hu' hv'] at he
    rw [join_assoc,χ.prod hv' hu']
    exact mul_eq_one_comm.mp he

end ConditionalPowers.OriginalReturnClass
