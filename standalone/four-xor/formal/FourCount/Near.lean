module

public import FourCount.FreePair

@[expose] public section

open Module

namespace FourCount

noncomputable section

variable {n d : ℕ}

/-- Encoding a rank-at-most-d map by two narrow maps. -/
lemma narrow (T : Space n →ₗ[F] Space n) (h : finrank F (LinearMap.range T) ≤ d) :
    ∃ A : Space d →ₗ[F] Space n, ∃ B : Space n →ₗ[F] Space d, A.comp B = T := by
  let R := LinearMap.range T
  let Q := Space (d - finrank F R)
  have hd : finrank F (R × Q) = finrank F (Space d) := by
    rw [finrank_prod, dim_space, dim_space]
    exact Nat.add_sub_of_le h
  let e := LinearEquiv.ofFinrankEq _ _ hd
  refine ⟨R.subtype.comp ((LinearMap.fst F R Q).comp e.symm.toLinearMap),
          e.toLinearMap.comp ((LinearMap.inl F R Q).comp T.rangeRestrict), ?_⟩
  apply LinearMap.ext
  intro x
  change (e.symm (e (T.rangeRestrict x, 0))).1.val = T x
  rw [e.symm_apply_apply]
  rfl

def Near (C : Mat n) (d : ℕ) := {X : Mat n // (C * X - X * C).rank ≤ d}

instance (C : Mat n) (d : ℕ) : Finite (Near C d) := by unfold Near; infer_instance

lemma toLin_mul (C X : Mat n) :
    Matrix.toLin' (C * X) = (Matrix.toLin' C).comp (Matrix.toLin' X) :=
  Matrix.mulVecLin_mul C X

lemma encode_unique {D Q : Submodule F (Space n)} {T X Y : Space n →ₗ[F] Space n}
    (hspan : (D ⊔ D.map T) ⊔ Q = ⊤)
    (hd : X.domRestrict D = Y.domRestrict D)
    (hq : X.domRestrict Q = Y.domRestrict Q)
    (hc : T.comp X - X.comp T = T.comp Y - Y.comp T) : X = Y := by
  have h₁ (x) (hx : x ∈ D) : X x = Y x := LinearMap.congr_fun hd ⟨x,hx⟩
  have h₂ (x) (hx : x ∈ Q) : X x = Y x := LinearMap.congr_fun hq ⟨x,hx⟩
  have h₃ (x) (hx : x ∈ D) : X (T x) = Y (T x) := by
    have e := LinearMap.congr_fun hc x
    change T (X x) - X (T x) = T (Y x) - Y (T x) at e
    rw [h₁ x hx] at e
    exact sub_right_inj.mp e
  apply LinearMap.ext
  intro x
  have hx : x ∈ ((D ⊔ D.map T) ⊔ Q : Submodule F (Space n)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨x,hxd,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, map_add, h₁ x hxd, h₂ z hz, h₃ y hy, map_add, map_add]

end

end FourCount
