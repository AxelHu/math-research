module
public import CommutingLifts.CommonGraphsTwo

/-!
# Transport the rank and the local rigidity constraint along vertex inclusions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical
variable {V W : Type} {G : Net V} {f : W → V}
variable {k : ℕ} {x y : W}

def pull (G : Net V) (f : W → V) : Net W where
  Adj i j := G.Adj (f i) (f j)
  flip h := G.flip h
  ne h e := G.ne h (congrArg f e)

variable [LinearOrder W] [LinearOrder V] {s t : Finset W}

theorem image_drop (hf : Function.Injective f) (s : Finset W) (x y : W) :
    (drop s x y).image f = drop (s.image f) (f x) (f y) := by
  ext v
  rw [in_drop,mem_image,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨h,a,b⟩ := in_drop.mp hi
    exact ⟨⟨i,h,rfl⟩,hf.ne a,hf.ne b⟩
  rintro ⟨⟨i,hi,rfl⟩,a,b⟩
  exact ⟨i,in_drop.mpr ⟨hi,mt (congrArg f) a,mt (congrArg f) b⟩,rfl⟩

omit [LinearOrder W] in
theorem pull_link (h : (G.pull f).Link s x y) : G.Link (s.image f) (f x) (f y) :=
  ⟨mem_image_of_mem _ h.left,mem_image_of_mem _ h.right,h.edge⟩

omit [LinearOrder W] in
theorem pull_nb (G : Net V) (f : W → V) (s : Finset W) (i : W) :
    ((G.pull f).nb s i).image f = G.nb (s.image f) (f i) := by
  ext v
  simp only [mem_image,mem_nb,pull]
  constructor
  · rintro ⟨x,⟨h,e⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,e⟩
  rintro ⟨⟨x,h,rfl⟩,e⟩
  exact ⟨x,⟨h,e⟩,rfl⟩

theorem pull_size (G : Net V) (hf : Function.Injective f) (s : Finset W) :
    (G.pull f).size s = G.size (s.image f) := by
  have he : ∑ i ∈ s, (G.pull f).degree s i = ∑ j ∈ s.image f, G.degree (s.image f) j := by
    rw [sum_image hf.injOn]
    refine sum_congr rfl fun i _ => ?_
    rw [degree,degree,← pull_nb,card_image_of_injective _ hf]
  rw [degree_sum,degree_sum] at he
  omega

omit [LinearOrder W] in
theorem mem_pull (hf : Function.Injective f) {x : W} {t : Finset W} :
    f x ∈ t.image f ↔ x ∈ t := by
  constructor
  · intro h
    obtain ⟨y,hy,hx⟩ := mem_image.mp h
    exact hf hx ▸ hy
  exact mem_image_of_mem f

omit [LinearOrder W] in
theorem pull_basis (hf : Function.Injective f) :
    (G.pull f).Basis s t ↔ G.Basis (s.image f) (t.image f) := by
  constructor
  · intro h
    refine ⟨(image_subset_image_iff hf).mpr h.sub,?_,?_⟩
    · intro u v he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he.left
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he.right
      rw [mem_pull hf,mem_pull hf]
      exact h.cover ⟨hi,hj,he.edge⟩
    intro u v he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he.left
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he.right
    exact h.clean (u:=i) (v:=j) ⟨hi,hj,he.edge⟩
  intro h
  refine ⟨?_,?_,fun _ _ he => h.clean (pull_link he)⟩
  · exact fun _ e => (mem_pull hf).mp (h.sub (mem_image_of_mem _ e))
  intro i j he
  have hu := h.cover (pull_link he)
  rwa [mem_pull hf,mem_pull hf] at hu

theorem Rank.forward (h : (G.pull f).Rank s k) (hf : Function.Injective f) :
    G.Rank (s.image f) k := by
  induction k generalizing s with
  | zero =>
    rw [Rank] at h ⊢
    intro x y e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e.left
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e.right
    exact h (u:=i) (v:=j) ⟨hi,hj,e.edge⟩
  | succ k ih =>
    obtain ⟨x,y,e⟩ := h.edge
    rw [Rank]
    refine ⟨⟨_,_,pull_link e⟩,?_⟩
    intro u v he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he.left
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he.right
    rw [← image_drop hf]
    exact ih (h.after ⟨hi,hj,he.edge⟩)

theorem Rigid.forward (h : (G.pull f).Rigid s) (hf : Function.Injective f) :
    G.Rigid (s.image f) := by
  obtain ⟨a,b,p⟩ := h.exists_pair
  refine ⟨⟨f a,f b,hf.ne p.ne,?_⟩,?_⟩
  · simpa using (pull_basis hf).mp p.basis
  intro x y e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp e.left
  obtain ⟨j,hj,rfl⟩ := mem_image.mp e.right
  have e' : (G.pull f).Two s i j :=
    ⟨mt (congrArg f) e.ne,(pull_basis hf).mpr (by simpa using e.basis)⟩
  rw [← pull_nb,← pull_nb]
  rcases h.every e' with ⟨hd,hm⟩|⟨h₁,h₂,hl⟩
  · left
    rw [card_image_of_injective _ hf,card_image_of_injective _ hf]
    refine ⟨?_,hm⟩
    rw [Finset.disjoint_left]
    intro z a b
    obtain ⟨l,hl,rfl⟩ := mem_image.mp a
    exact Finset.disjoint_left.mp hd hl ((mem_pull hf).mp b)
  right
  rw [card_image_of_injective _ hf,card_image_of_injective _ hf]
  exact ⟨h₁,h₂,hl.imp (image_subset_image_iff hf).mpr (image_subset_image_iff hf).mpr⟩

end Net

end CommonGraphs

end
end CommutingLifts
