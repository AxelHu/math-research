module
public import ChainComparison.Chain
public import ChainComparison.Ambient
public import ChainComparison.Action

/-!
# Intrinsic top actions of chains and the transition maps
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]


def RingData.data (D : RingData R k) : Local.Data R k 2 :=
  ⟨D.π,D.red,D.onto,D.ker,D.cube,D.soc⟩

section
variable {D : RingData R k} {P : Step I k} {x : I → R} {r : Row I k}

/-- Kernel of multiplication from the top into the socle. -/
lemma Rep.kernel (h : Rep D P x r) : D.π ^ 2 • x = 0 ↔ r.1 = 0 := by
  obtain ⟨_,a,ha,b,hb,c,rfl,rfl⟩ := h
  have he := soc_smul D (x := pack D a b c) (y := 0)
  rw [smul_zero,bar_pack,bar_zero] at he
  exact he

/-- Inclusion of steps need not be injective on tops. The formula does
not involve the coefficient ring or any choice of lift. -/
lemma Rep.transition {α : Type*} [LinearOrder α] {C : α → Step I k} (h : Nested C)
    {i j : α} (hij : i ≤ j) (hx : Rep D (C i) x r) :
    Rep D (C j) x (act (C i) (C j) LinearMap.id 0 0 r) := by
  have hf : Digit D (LinearMap.id : Mat k I I) LinearMap.id := by
    refine ⟨fun _ => rfl,?_⟩
    intro U V ha x hx
    have huv : U ⊆ V := by
      classical
      intro a h₁
      have hv : Pi.single a (1 : k) ∈ coord k U :=
        fun l hl => Pi.single_eq_of_ne (by rintro rfl; exact hl h₁) _
      by_contra hh
      simpa using ha _ hv a hh
    exact coord_mono huv hx
  have hg : Digit D (0 : Mat k I I) 0 :=
    ⟨fun _ => bar_zero _,fun {_ V} _ _ _ => (coord R V).zero_mem⟩
  have he : assemble D (LinearMap.id : Mat R I I) 0 0 = LinearMap.id := by
    simp [assemble]
  have hp : Preserves D (C i) (C j) (assemble D LinearMap.id 0 0) := by
    rw [he]
    exact fun _ hu => h.mono D hij hu
  have hs := actual_action hf hg hg (necessary hf hg hg hp) hx
  rwa [he,LinearMap.id_apply] at hs

end

section
variable {α M N : Type*} [Preorder α] [OrderTop α]
    {D : RingData R k} {Y : α → Submodule R (M → R)} {Z : α → Submodule R (N → R)}
    {P : α → Step I k} {Q : α → Step J k}
    {A : (I → R) ≃ₗ[R] (M → R)} {B : (J → R) ≃ₗ[R] (N → R)}

/-- Simultaneous top actions of actual chain maps. The maps are only
defined on the final submodule. The tests at all steps, including the
final one, force values to lie in the matching target submodules. -/
def OnChain (D : RingData R k) (Y : α → Submodule R (M → R))
    (P : α → Step I k) (Q : α → Step J k)
    (A : (I → R) ≃ₗ[R] (M → R)) (B : (J → R) ≃ₗ[R] (N → R))
    (T : α → Row I k → Row J k) : Prop :=
  ∃ g : (Y ⊤) →ₗ[R] (N → R), ∀ i (x : ↥(Y ⊤)) r, Rep D (P i) (A.symm x) r →
    Rep D (Q i) (B.symm (g x)) (T i r)

variable (D) (hY : Monotone Y) (hA : ∀ i, (Y i).comap A.toLinearMap = test D (P i))
    (T : α → Row I k → Row J k)
include hY hA

lemma onChain_iff_realized : OnChain D Y P Q A B T ↔ Realized D P Q T := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨G,hG⟩ := D.data.ambient _ (Y ⊤).subtype_injective g
    let H := B.symm.toLinearMap.comp (G.comp A.toLinearMap)
    have he i x r (hx : Rep D (P i) x r) : Rep D (Q i) (H x) (T i r) := by
      have hx' : A x ∈ Y i := by
        change x ∈ (Y i).comap A.toLinearMap
        rw [hA];exact hx.1
      let v : ↥(Y ⊤) := ⟨A x,hY le_top hx'⟩
      have hrep : Rep D (P i) (A.symm v) r := by
        change Rep D _ (A.symm (A x)) _
        rwa [A.symm_apply_apply]
      change Rep D (Q i) (B.symm (G ((Y ⊤).subtype v))) (T i r)
      rw [hG]; exact hg i _ _ hrep
    refine ⟨H,fun i => ⟨?_,he i⟩⟩
    intro x hx
    obtain ⟨r,hr⟩ := rep_exists hx
    exact (he i x r hr).1
  · rintro ⟨H,hH⟩
    refine ⟨B.toLinearMap.comp (H.comp (A.symm.toLinearMap.comp (Y ⊤).subtype)),?_⟩
    intro i x r hx
    change Rep D _ (B.symm (B (H (A.symm x)))) _
    rw [B.symm_apply_apply]
    exact (hH i).2 _ _ hx

theorem onChain_iff [Fintype I] :
    OnChain D Y P Q A B T ↔ Allowed P Q T := by
  rw [onChain_iff_realized D hY hA,action_iff]

end

section
variable {α M N : Type*} [LinearOrder α] [OrderTop α]
  (D : RingData R k) (Y : α → Submodule R (M → R)) (Z : α → Submodule R (N → R))
  (P : α → Step I k) (Q : α → Step J k)
  (A : (I → R) ≃ₗ[R] (M → R)) (B : (J → R) ≃ₗ[R] (N → R))

/-- Same actions, explicitly requiring a map between the two last
submodules preserving every step, including all inclusions. -/
def Induced (T : α → Row I k → Row J k) : Prop :=
  ∃ g : (Y ⊤) →ₗ[R] (Z ⊤), (∀ i (x : ↥(Y ⊤)), (x : M → R) ∈ Y i → (g x : N → R) ∈ Z i) ∧
    ∀ i (x : ↥(Y ⊤)) r, Rep D (P i) (A.symm x) r →
      Rep D (Q i) (B.symm (g x)) (T i r)

variable {Y Z P Q A B}

theorem induced_iff [Fintype I] (hY : Monotone Y)
    (hA : ∀ i, (Y i).comap A.toLinearMap = test D (P i))
    (hB : ∀ i, (Z i).comap B.toLinearMap = test D (Q i))
    (T : α → Row I k → Row J k) :
    Induced D Y Z P Q A B T ↔ Allowed P Q T := by
  rw [← onChain_iff D hY hA (B := B)]
  constructor
  · rintro ⟨g,_,hg⟩
    exact ⟨(Z ⊤).subtype.comp g,hg⟩
  · rintro ⟨g,hg⟩
    have hm i (x : ↥(Y ⊤)) (hx : (x : M → R) ∈ Y i) : g x ∈ Z i := by
      have ht : A.symm x ∈ test D (P i) := by
        rw [← hA,Submodule.mem_comap,LinearEquiv.coe_toLinearMap,A.apply_symm_apply]
        exact hx
      obtain ⟨r,hr⟩ := rep_exists ht
      have hh := (hg i x r hr).1
      rwa [← hB,Submodule.mem_comap,LinearEquiv.coe_toLinearMap,B.apply_symm_apply] at hh
    exact ⟨g.codRestrict (Z ⊤) (fun x => hm ⊤ x x.2),hm,hg⟩

/-- Simultaneous comparison for any pair of actual chains. Nothing is
assumed about their layer flags or relative positions. -/
theorem compare [Fintype α] [Fintype M] [Fintype N]
    (hY : Monotone Y) (hZ : Monotone Z) :
    ∃ I' : Set (M → k), ∃ J' : Set (N → k),
    ∃ _ : Fintype I', ∃ _ : Fintype J',
    ∃ A' : (I' → R) ≃ₗ[R] (M → R), ∃ B' : (J' → R) ≃ₗ[R] (N → R),
    ∃ P' : α → Step I' k, ∃ Q' : α → Step J' k, Nested P' ∧ Nested Q' ∧
    (∀ i, (Y i).comap A'.toLinearMap = test D (P' i)) ∧
    (∀ i, (Z i).comap B'.toLinearMap = test D (Q' i)) ∧
    ∀ (S : Type*) [CommRing S] (D' : RingData S k) (T : α → Row I' k → Row J' k),
      Induced D Y Z P' Q' A' B' T ↔
        Induced D' (fun i => test D' (P' i)) (fun j => test D' (Q' j))
          P' Q' (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) T := by
  obtain ⟨I',hi,A',P',hp,ha⟩ := normal_form D hY
  obtain ⟨J',hj,B',Q',hq,hb⟩ := normal_form D hZ
  refine ⟨I',J',hi,hj,A',B',P',Q',hp,hq,ha,hb,?_⟩
  intro S _ D' T
  rw [induced_iff D hY ha hb,induced_iff D' (hp.mono D') (fun _ => rfl) (fun _ => rfl)]

end

end Triple

end
end PhasePrices.ChainComparison
