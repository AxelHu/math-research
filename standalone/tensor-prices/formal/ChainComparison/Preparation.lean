module
public import ChainComparison.LiftBasis
public import ChainComparison.Normal

/-!
# Preparing the two leading flags and the linear correction
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]


variable (D : RingData R k) {α : Type*} [Fintype α] [LinearOrder α]

/-- Initial two layers in true coordinates. -/
structure Prepared (Y : Submodule R (I → R)) (U V : Set I) : Prop where
  first : layer D 0 Y = coord k U
  second : layer D 1 Y = coord k V
  lifted : coord R U ≤ Y

lemma prepare [Fintype I] {Y : α → Submodule R (I → R)} (hY : Monotone Y) :
    ∃ S : Set (I → k), ∃ _ : Fintype S, ∃ A : (S → R) ≃ₗ[R] (I → R),
    ∃ U V : α → Set S, Monotone U ∧ Monotone V ∧
      ∀ i, Prepared D ((Y i).comap A.toLinearMap) (U i) (V i) := by
  obtain ⟨S,hS,b,h₀,h₁⟩ := Flags.two ((layer_mono D 0).comp hY) ((layer_mono D 1).comp hY)
  choose x hx hx' using fun j => simultaneous_lift D hY 0 (b j)
  obtain ⟨A,he,ha⟩ := basis_lift D hx
  let Z (n : ℕ) (i : α) := {j | b j ∈ layer D n (Y i)}
  have hZ (n) : Monotone (Z n) := fun _ _ hij _ hj => layer_mono D n (hY hij) hj
  refine ⟨S,hS,A,Z 0,Z 1,hZ 0,hZ 1,fun i => ⟨?_,?_,?_⟩⟩
  · ext v
    exact (pull_layer D ha _ _ _).trans (h₀ i v)
  · ext v
    exact (pull_layer D ha _ _ _).trans (h₁ i v)
  · rw [he]
    exact extend_maps fun j hj => by simpa only [pow_zero,one_smul] using hx' j i hj

/-- Lifting the second flag can leave a common linear correction
in the last layer. No second adapted change of basis is taken. -/
lemma correction [Fintype I] {Y : α → Submodule R (I → R)} (hY : Monotone Y)
    {V : α → Set I} (hV : ∀ i, layer D 1 (Y i) = coord k (V i)) :
    ∃ Z : Mat R I I, ∃ L : Mat k I I, (∀ b, bar D (Z b) = L (bar D b)) ∧
      ∀ i, ∀ b ∈ coord R (V i), D.π • b + D.π ^ 2 • Z b ∈ Y i := by
  classical
  let e := Pi.basisFun R I
  choose y hy hy' using fun j => simultaneous_lift D hY 1 (bar D (e j))
  choose z hz using fun j => (bar_ker D).mp
    (show bar D (y j - e j) = 0 by rw [bar_sub,hy,sub_self])
  refine ⟨extend z,extend (fun j => bar D (z j)),extend_res D z,?_⟩
  have h i : coord R (V i) ≤ (Y i).comap (extend (fun j => D.π • y j)) := by
    apply extend_maps
    intro j hj
    have he : e j ∈ coord R (V i) := by
      rw [show e j = Pi.single j (1 : R) from Pi.basisFun_apply _ _ _]
      intro l hl
      exact Pi.single_eq_of_ne (by rintro rfl;exact hl hj) _
    have hmem : bar D (e j) ∈ layer D 1 (Y i) := by rw [hV]; exact bar_mem D he
    simpa only [pow_one] using hy' j i hmem
  have he : extend (fun j => D.π • y j) =
      D.π • (LinearMap.id : Mat R I I) + D.π ^ 2 • extend z := by
    apply e.ext
    intro j
    simp only [e,extend,Module.Basis.constr_basis,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.id_apply]
    rw [sq,mul_smul,← hz,smul_sub,add_sub_cancel]
  intro i b hb
  rw [he] at h
  exact h i hb

end Triple

end
end PhasePrices.ChainComparison
