import ConicDetection.BoundaryCells

/-!
# Split coordinates at the quadratic boundary

A full cell annihilates an isotropic direction. Two cells in a column
give independent coordinates as soon as some solution is independent
of a fixed witness modulo common translations.
-/

namespace ConicDetection.Near

open Finset PhaseDetection PhaseDetection.Refinement

variable {I J K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {x y z w : Tables I V}

def planeMap (hx : x ∈ matchingSpace L π τ) (hy : y ∈ matchingSpace L π τ) :
    (V × K × K) →ₗ[K] matchingSpace L π τ where
  toFun uv := ⟨flat uv.1 + (uv.2.1 • x + uv.2.2 • y),
    (matchingSpace L π τ).add_mem (flat_mem _)
      ((matchingSpace L π τ).add_mem ((matchingSpace L π τ).smul_mem _ hx)
        ((matchingSpace L π τ).smul_mem _ hy))⟩
  map_add' a b := by
    apply Subtype.ext
    change flat (a.1 + b.1) + ((a.2.1 + b.2.1) • x + (a.2.2 + b.2.2) • y) =
      flat a.1 + (a.2.1 • x + a.2.2 • y) + (flat b.1 + (b.2.1 • x + b.2.2 • y))
    change flat a.1 + flat b.1 + _ = _
    rw [add_smul, add_smul]
    abel
  map_smul' a b := by
    apply Subtype.ext
    change flat (a • b.1) + ((a * b.2.1) • x + (a * b.2.2) • y) =
      a • (flat b.1 + (b.2.1 • x + b.2.2 • y))
    rw [smul_add, smul_add, smul_smul, smul_smul]
    rfl

theorem plane_injective {a b j : I}
    (hx : x ∈ matchingSpace L π τ) (hy : y ∈ matchingSpace L π τ)
    (hax : gap (K := K) a j x ≠ 0) (hbx : gap (K := K) b j x = 0)
    (hay : gap (K := K) a j y = 0) (hby : gap (K := K) b j y ≠ 0) :
    Function.Injective (planeMap hx hy) := by
  apply (injective_iff_map_eq_zero _).2
  rintro ⟨v,u,t⟩ h
  have he : flat v + (u • x + t • y) = 0 := congrArg Subtype.val h
  have hu := congrArg (gap (K := K) a j) he
  have ht := congrArg (gap (K := K) b j) he
  simp only [map_add, map_smul, flat_gap, hay, hbx, smul_zero, zero_add, add_zero,
    map_zero, smul_eq_zero, or_iff_left hax, or_iff_left hby] at hu ht
  subst u t
  simp only [zero_smul, add_zero] at he
  have hv : v = 0 := congrArg (fun s : Tables I V => s.1 j) he
  subst v
  rfl

variable [Fintype J] [Fintype I] [DecidableEq K]
variable {Q : QuadraticForm K V} {r : ℕ}

theorem plane_surjective [DecidableEq I]
    (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (hsep : r < Fintype.card J) (hm : z ∈ matchingSpace L π τ) (hd : defectForm I Q z ≠ 0)
    {a b j : I} (ha : a ∈ full π r j) (hb : b ∈ full π r j) (hab : a ≠ b)
    (hx : x ∈ matchingSpace L π τ) (hy : y ∈ matchingSpace L π τ)
    (hax : gap (K := K) a j x ≠ 0) (hbx : gap (K := K) b j x = 0)
    (hay : gap (K := K) a j y = 0) (hby : gap (K := K) b j y ≠ 0) :
    Function.Surjective (planeMap hx hy) := by
  rintro ⟨s,hs⟩
  obtain ⟨u,hu⟩ := gap_line hL hsep ha hx hax hs
  obtain ⟨t,ht⟩ := gap_line hL hsep hb hy hby hs
  let S := matchingSpace L π τ
  have hw := S.sub_mem hs (S.add_mem (S.smul_mem u hx) (S.smul_mem t hy))
  obtain ⟨v,hv⟩ := two_zero (j := j) hL hn hsep hm hd hw hab
    (by simp [hu, hay]) (by simp [ht, hbx])
  exact ⟨(v,u,t),Subtype.ext (sub_eq_iff_eq_add.mp hv).symm⟩

theorem plane_form (hL : Agreement L r) (hsep : r < Fintype.card J)
    (hm : z ∈ matchingSpace L π τ) (hd : defectForm I Q z ≠ 0)
    (hx : x ∈ matchingSpace L π τ) (hy : y ∈ matchingSpace L π τ)
    (hx0 : defectForm I Q x = 0) (hy0 : defectForm I Q y = 0)
    (hs : Function.Surjective (planeMap hx hy)) :
    ∃ c : K, c ≠ 0 ∧ ∀ uv, defectForm I Q (planeMap hx hy uv).val = c * uv.2.1 * uv.2.2 := by
  obtain ⟨B,add⟩ := (defectForm I Q).exists_companion
  have he (uv : V × K × K) :
      defectForm I Q (planeMap hx hy uv).val = B x y * uv.2.1 * uv.2.2 := by
    let S := matchingSpace L π τ
    have hw := S.add_mem (S.smul_mem uv.2.1 hx) (S.smul_mem uv.2.2 hy)
    have htr := Match.defect_translate hw (hL.separates hsep) Q uv.1
    change defectForm I Q (flat uv.1 + (uv.2.1 • x + uv.2.2 • y)) = _
    calc
      _ = defectForm I Q (uv.2.1 • x + uv.2.2 • y) := by
        rw [defectForm_apply, defectForm_apply]
        exact htr
      _ = _ := by
        simp only [add, QuadraticMap.map_smul, hx0, hy0, map_smul, LinearMap.smul_apply,
          smul_eq_mul]
        ring
  refine ⟨B x y, ?_, he⟩
  intro h
  obtain ⟨uv,huv⟩ := hs ⟨z,hm⟩
  have heq := he uv
  rw [huv, h, zero_mul, zero_mul] at heq
  exact hd heq

end ConicDetection.Near
