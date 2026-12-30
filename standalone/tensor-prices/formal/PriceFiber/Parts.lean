module

public import PriceFiber.Word

/-! Partitioning all generators over the same target labels. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum

variable {a : ℕ} {R : Type*} [CommMonoid R] {F : Fin a → R → Prop}
variable {M N : Marks a} {x y : R}

theorem Word.many {J : Type*} [Fintype J] {Y : J → Marks a}
    (h : Word F M x) (he : M = ∑ j, Y j) :
    ∃ u : J → R, x = ∏ j, u j ∧ ∀ j, Word F (Y j) (u j) := by
  classical
  suffices t : ∀ s : Finset J, ∀ m z, Word F m z → m = ∑ j ∈ s, Y j →
      ∃ u : J → R, z = ∏ j ∈ s, u j ∧ ∀ j ∈ s, Word F (Y j) (u j) by
    simpa using t univ M x h he
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro m z hw hm
    rw [sum_empty] at hm
    exact ⟨fun _ => 1,by rw [prod_empty]; exact hw.empty (by simp [hm]),by simp⟩
  | @insert j s hj ih =>
    intro m z hw hm
    rw [sum_insert hj] at hm
    obtain ⟨u,v,rfl,hu,hv⟩ := hw.cut hm
    obtain ⟨d,rfl,hd⟩ := ih _ _ hv rfl
    refine ⟨Function.update d j u, ?_, ?_⟩
    · rw [prod_insert hj,Function.update_self]
      congr 1
      exact prod_congr rfl fun k hk => (Function.update_of_ne (ne_of_mem_of_not_mem hk hj) _ _).symm
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · simpa using hu
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hj)]
        exact hd _ hk

variable {p : ℕ} [NeZero a] {C J : Type*} [Fintype J]
variable {X : Paint C a} {f : C → R}

def Colored (F : Fin a → R → Prop) (X : Paint C a) (f : C → R) :=
  ∀ c, Word F (X c) (f c)

omit [NeZero a] in
theorem Colored.cut {U V : Paint C a} (h : Colored F X f) (he : X=U+V) :
    ∃ u v, f=u*v ∧ Colored F U u ∧ Colored F V v := by
  choose u v hv hw hw' using fun c => (h c).cut
    (show X c = U c + V c from congrFun he c)
  exact ⟨u,v,funext hv,hw,hw'⟩

theorem Colored.split (hp : 1 < p) {S : J → Paint C a}
    (h : Colored F X f) (hs : Covers p X (∑ j, S j)) :
    ∃ (Y : J → Paint C a) (u : J → C → R), f = ∏ j, u j ∧ X = ∑ j, Y j ∧
      ∀ j, Colored F (Y j) (u j) ∧ Covers p (Y j) (S j) := by
  have step (c : C) :
      ∃ (A : J → Marks a) (w : J → R), f c = ∏ j, w j ∧ X c = ∑ j, A j ∧
        ∀ j, Word F (A j) (w j) ∧ Above p (A j) (S j c) := by
    have he := hs c
    have he' := Finset.sum_apply (M := fun _ : C => Marks a) c univ S
    have hmem : Above p (X c) (∑ j, S j c) := he' ▸ he
    obtain ⟨A,hA,hm⟩ := Above.sum_parts univ (fun j => S j c) hmem hp
    obtain ⟨w,hw,hw'⟩ := (h c).many hA
    exact ⟨A,w,hw,hA,fun j => ⟨hw' j,hm _ (mem_univ _)⟩⟩
  choose A w he hs' hb using step
  exact ⟨fun j c => A c j,fun j c => w c j,
    funext (fun c => (he c).trans (Finset.prod_apply (M := fun _ : C => R) c univ (fun j c => w c j)).symm),
    funext (fun c => (hs' c).trans (Finset.sum_apply (M := fun _ : C => Marks a) c univ (fun j c => A c j)).symm),
    fun j => ⟨fun c => (hb c j).1,fun c => (hb c j).2⟩⟩

end PhasePrices.Fiber
