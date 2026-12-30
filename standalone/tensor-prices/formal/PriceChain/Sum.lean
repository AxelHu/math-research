module
public import PriceChain.Paths

@[expose] public section

/-!
# Congruence and direct sums of arbitrary pencils

The construction with finite trajectories respects simultaneous
changes of basis and finite orthogonal direct sums exactly.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

def Congruent (C D : Form K X) (G H : Form K Y) : Prop :=
  ∃ e : X ≃ₗ[K] Y, (∀ x y, G (e x) (e y) = C x y) ∧ ∀ x y, H (e x) (e y) = D x y

variable {C D : Form K X} {G H : Form K Y} {n : ℕ}

theorem Equivalent.symm {A : Series K X} {B : Series K Y}
    (h : Equivalent A B) : Equivalent B A := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,fun i x y => by simpa using (he i (e.symm x) (e.symm y)).symm⟩

theorem Equivalent.trans {A : Series K X} {B : Series K Y} {T : Series K Z}
    (h : Equivalent A B) (g : Equivalent B T) : Equivalent A T := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := g
  exact ⟨e.trans f,fun i x y => (hf i (e x) (e y)).trans (he i x y)⟩

theorem Equivalent.join_right {A : Series K X} {B : Series K Y}
    (h : Equivalent A B) (T : Series K Z) : Equivalent (join A T) (join B T) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.prodCongr (LinearEquiv.refl K Z),fun i x y =>
    congrArg (· + T i x.2 y.2) (he i x.1 y.1)⟩

lemma Path.map {x : ℕ → X} (hx : Path C D n x) {e : X ≃ₗ[K] Y}
    (hc : ∀ x y, G (e x) (e y) = C x y) (hd : ∀ x y, H (e x) (e y) = D x y) :
    Path G H n (fun i => e (x i)) where
  stop i hi := by rw [hx.stop i hi,map_zero]
  step i y := by
    obtain ⟨z,rfl⟩ := e.surjective y
    simp only [hc,hd]
    exact hx.step i z

lemma map_active {x : ℕ → X} (hx : x ∈ active C D n) {e : X ≃ₗ[K] Y}
    (hc : ∀ x y, G (e x) (e y) = C x y) (hd : ∀ x y, H (e x) (e y) = D x y) :
    (fun i => e (x i)) ∈ active G H n := by
  refine ⟨hx.1.map hc hd,fun z hz => ?_⟩
  have hz' : Path C D n (fun i => e.symm (z i)) :=
    hz.map (fun u v => by simpa using (hc (e.symm u) (e.symm v)).symm)
      (fun u v => by simpa using (hd (e.symm u) (e.symm v)).symm)
  have he := hx.2 _ hz'
  simpa only [← hc,e.apply_symm_apply] using he

theorem Congruent.extract (h : Congruent C D G H) (n : ℕ) :
    Equivalent (moments C D n) (moments G H n) := by
  obtain ⟨e,hc,hd⟩ := h
  let f : active C D n ≃ₗ[K] active G H n :=
    { toFun := fun x => ⟨_,map_active x.property hc hd⟩
      invFun := fun z => ⟨_,map_active (e := e.symm) z.property
        (fun u v => by simpa using (hc (e.symm u) (e.symm v)).symm)
        (fun u v => by simpa using (hd (e.symm u) (e.symm v)).symm)⟩
      left_inv := fun x => Subtype.ext (funext fun i => e.symm_apply_apply (x.val i))
      right_inv := fun z => Subtype.ext (funext fun i => e.apply_symm_apply (z.val i))
      map_add' := fun x y => Subtype.ext (funext fun i => map_add e (x.val i) (y.val i))
      map_smul' := fun a x => Subtype.ext (funext fun i => map_smul e a (x.val i)) }
  exact ⟨f,fun i x y => hc (x.val i) (y.val 0)⟩

lemma path_join {x : ℕ → X × Y} :
    Path (block C G) (block D H) n x ↔
      Path C D n (fun i => (x i).1) ∧ Path G H n (fun i => (x i).2) := by
  constructor
  · intro h
    exact ⟨⟨fun i hi => congrArg Prod.fst (h.stop i hi),
        fun i z => by simpa using h.step i (z,0)⟩,
      ⟨fun i hi => congrArg Prod.snd (h.stop i hi),
        fun i z => by simpa using h.step i (0,z)⟩⟩
  rintro ⟨hx,hy⟩
  refine ⟨fun i hi => Prod.ext (hx.stop i hi) (hy.stop i hi),fun i z => ?_⟩
  exact ⟨congrArg₂ (· + ·) (hx.step i z.1).1 (hy.step i z.2).1,
    congrArg₂ (· + ·) (hx.step i z.1).2 (hy.step i z.2).2⟩

lemma active_join {x : ℕ → X × Y} :
    x ∈ active (block C G) (block D H) n ↔
      (fun i => (x i).1) ∈ active C D n ∧ (fun i => (x i).2) ∈ active G H n := by
  constructor
  · intro h
    have hh := path_join.mp h.1
    refine ⟨⟨hh.1,fun z hz => ?_⟩,⟨hh.2,fun z hz => ?_⟩⟩
    · simpa using h.2 (fun i => (z i,0)) (path_join.mpr ⟨hz,zero_path ..⟩)
    simpa using h.2 (fun i => (0,z i)) (path_join.mpr ⟨zero_path ..,hz⟩)
  rintro ⟨hx,hy⟩
  exact ⟨path_join.mpr ⟨hx.1,hy.1⟩,fun _ hz =>
    congrArg₂ (· + ·) (hx.2 _ (path_join.mp hz).1) (hy.2 _ (path_join.mp hz).2)⟩

theorem extract_join (C D : Form K X) (G H : Form K Y) (n : ℕ) :
    Equivalent (moments (block C G) (block D H) n) (join (moments C D n) (moments G H n)) := by
  let f : active (block C G) (block D H) n ≃ₗ[K] (active C D n × active G H n) :=
    { toFun := fun x => (⟨_,(active_join.mp x.property).1⟩,⟨_,(active_join.mp x.property).2⟩)
      invFun := fun z => ⟨fun i => (z.1.val i,z.2.val i),
        active_join.mpr ⟨z.1.property,z.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨f,fun _ _ _ => rfl⟩

end
end PhasePrices.Chain
