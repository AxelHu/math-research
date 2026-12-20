import ConditionalPowers.OriginalReturnDense

/-! The return lemma with one constant, one fixed auxiliary alphabet,
and the real identity component. Additional neutral words may be
selected at any scale without disturbing the three required properties. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords ResonantClocks.Resonance OriginalCanonicalCodes

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

def Sufficient (D : Set (Block S)) : Prop :=
  D ⊆ neutral S (componentLabel S) ∧ Reflects S D ∧
    affineSpan ℝ (fixed '' D) = ⊤ ∧ rotationGroup S D = component S

theorem sufficient_mono {D E : Set (Block S)} (h : Sufficient S D) (sub : D ⊆ E)
    (ok : E ⊆ neutral S (componentLabel S)) : Sufficient S E := by
  refine ⟨ok,fun c h' => h.2.1 c (fun w hw => h' w (sub hw)),?_,?_⟩
  · exact top_unique (h.2.2.1.symm.trans_le (affineSpan_mono _ (image_mono sub)))
  · exact le_antisymm ((rotationGroup_mono S ok).trans_eq (dense_component S))
      (h.2.2.2.symm.trans_le (rotationGroup_mono S sub))

theorem sufficient_span {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] (w : A → Block S) (h : Sufficient S (range w)) :
    affineSpan ℝ (range (code (blockLinear w) (blockShift w))) = ⊤ :=
  span_of_auxiliary S w h.2.2.1 Subset.rfl

variable [Nonempty S.J]

theorem fixed_alphabet (hc : ∀ i j, Comm S.d i j) :
    ∃ n : ℕ, ∃ w : Fin (n+1) → Block S, Sufficient S (range w) := by
  obtain ⟨U,fu,hu,hs⟩ := auxiliary S hc (componentLabel S)
  obtain ⟨V,fv,hv,hg⟩ := finite_rotations S hc
  obtain ⟨n,w,h,h',hr,_⟩ := alphabet S hc (componentLabel S)
    (fu.union fv) (union_subset hu hv)
  refine ⟨n,w,h',hr,?_,?_⟩
  · exact top_unique (hs.symm.trans_le
      (affineSpan_mono _ (image_mono (subset_union_left.trans h))))
  · exact le_antisymm ((rotationGroup_mono S h').trans_eq (dense_component S))
      (hg.symm.trans_le (rotationGroup_mono S (subset_union_right.trans h)))

theorem return_lemma (hc : ∀ i j, Comm S.d i j) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∃ w : Fin (n+1) → Block S,
      Sufficient S (range w) ∧ (∀ a, (w a).time ≤ C) ∧
      ∀ t : ℝ, 0 < t → ∀ x ∈ carrier S, ∃ v : Block S,
        readBlock (rotation S) v ∈ component S ∧
        t ≤ v.time ∧ v.time ≤ t+C ∧
        ∀ y ∈ carrier S, dist (applyWord S v.letters y) x ≤ C * exp (-t) := by
  obtain ⟨n,w,hw⟩ := fixed_alphabet S hc
  obtain ⟨a,_,hmax⟩ := Finset.univ.exists_max_image
    (fun i => (w i).time) Finset.univ_nonempty
  obtain ⟨D,_,h⟩ := narrow S hc (componentLabel S)
  let C := max (w a).time (max D (2*S.R))
  have ha : (w a).time ≤ C := le_max_left _ _
  refine ⟨C,(w a).pos.trans_le ha,n,w,hw,
    fun i => (hmax i (Finset.mem_univ _)).trans ha,?_⟩
  intro t ht x hx
  obtain ⟨v,hv,h1,h2,h3⟩ := h t ht x hx
  refine ⟨v,(neutral_iff S v).mp hv,h1,h2.trans (add_le_add_right
    ((le_max_left _ _).trans (le_max_right _ _)) _),?_⟩
  intro y hy
  rw [mul_comm C]
  exact (h3 y hy).trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_right _ _)) (exp_pos _).le)

end ConditionalPowers.OriginalReturnClass
