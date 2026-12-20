import HolomorphicOverlaps.PlaneRecord

/-!
# Counting restrictions by actual pairs, even under a finer filtration
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Field Set Function Finset

variable {ι I : Type*} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ} {t : ℕ}
  {F : ℂ → ℂ} {E : I → Prop} {X : I → ℂ → ℂ} {δ : ℝ}

lemma list_code (a : List ι) (ha : a.length = t) :
    ∃ u : Fin t → ι, List.ofFn u = a := by
  subst t
  exact ⟨a.get, List.ofFn_get a⟩

def recover (φ : ι → ℂ → ℂ) (O K : Set ℂ) (F : ℂ → ℂ)
    (u : (Fin t → ι) × (Fin t → ι)) : K → ℂ :=
  fun z => invFunOn (word φ (List.ofFn u.2)) O (F (word φ (List.ofFn u.1) z))

lemma Written.recover {Q : ℂ → ℂ} (h : Written Ω φ t F Q) (g : Monitor Ω O K φ)
    (hQ : State O Q δ) (hs : δ ≤ g.slack) :
    ∃ u : (Fin t → ι) × (Fin t → ι), History.recover φ O K F u = fun z : K => Q z := by
  obtain ⟨w,v,hw,hv,he⟩ := h
  obtain ⟨a,ha⟩ := list_code w hw
  obtain ⟨b,hb⟩ := list_code v hv
  refine ⟨(a,b), ?_⟩
  funext z
  simp only [History.recover, ha, hb, he z (subset_closure (g.subset z.prop))]
  exact (word_injective g.domain.letters g.domain.injective v).leftInvOn_invFunOn
    (g.domain.sub (hQ.images g hs z.prop))

theorem views_card [Fintype ι] [Fintype I] (g : Monitor Ω O K φ)
    (hs : δ ≤ g.slack) (hX : ∀ i, E i → State O (X i) δ)
    (h : ∀ i, E i → Written Ω φ t F (X i)) :
    (views E X K).card ≤ (Fintype.card ι ^ 2)^t := by
  classical
  have hu : views E X K ⊆ univ.image (recover (t := t) φ O K F) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hE := (mem_filter.mp hi).2
    obtain ⟨u,hu⟩ := (h i hE).recover g (hX i hE) hs
    exact mem_image.mpr ⟨u,mem_univ _,hu⟩
  refine ((Finset.card_le_card hu).trans Finset.card_image_le).trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq]
  exact (mul_pow _ _ _).symm.le

end HolomorphicOverlaps.History
