module

public import OrderedFaces.Face

@[expose] public section

/-!
# Integral generation on every support

For a saturated integer submodule it suffices to use the relations
of minimal nonempty support. The cancellation argument uses the
coordinates of a primitive vector as coefficients of a Bezout identity.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X J D : Type}

def Saturated (M : Submodule ℤ (X → ℤ)) : Prop :=
  ∀ (a : ℤ) (z : X → ℤ), a ≠ 0 → a • z ∈ M → z ∈ M

theorem saturated [Fintype X] [DecidableEq D] (L : J → X → D) :
    Saturated (relations L) := by
  intro a z ha h
  rw [relations, LinearMap.mem_ker, map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left ha

def Circuit (M : Submodule ℤ (X → ℤ)) (A : Finset X) : Prop :=
  (∃ z ∈ onSet M A, z ≠ 0) ∧
    ∀ B ⊂ A, ∀ z ∈ onSet M B, z = 0

theorem circuit_nonempty {M : Submodule ℤ (X → ℤ)} {A : Finset X}
    (h : Circuit M A) : A.Nonempty := by
  obtain ⟨z, hz, he⟩ := h.1
  obtain ⟨x, hx⟩ := Function.ne_iff.mp he
  exact ⟨x, inside hz hx⟩

private theorem primitive {M : Submodule ℤ (X → ℤ)} {A : Finset X}
    (h : Saturated M) {z : X → ℤ} (hz : z ∈ onSet M A) (hne : z ≠ 0) :
    ∃ u ∈ onSet M A, (1 : ℤ) ∈ Submodule.span ℤ (Set.range u) := by
  let I := Submodule.span ℤ (Set.range z)
  let d := Submodule.IsPrincipal.generator I
  have hx (x : X) : ∃ a : ℤ, z x = d * a := by
    have hm : z x ∈ I := Submodule.subset_span (Set.mem_range_self x)
    obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hm
    exact ⟨a, ha.trans (mul_comm _ _)⟩
  choose u hu using hx
  have hd : d ≠ 0 := fun h₀ => hne (funext fun x => by rw [hu, h₀, zero_mul]; rfl)
  have he : d • u = z := funext fun x => (hu x).symm
  refine ⟨u, ⟨h d u hd (he.symm ▸ hz.1), ?_⟩, ?_⟩
  · intro x h₀
    exact (mul_eq_zero.mp ((hu x).symm.trans (hz.2 x h₀))).resolve_left hd
  let J := Submodule.span ℤ (Set.range u)
  let f : ℤ →ₗ[ℤ] ℤ := LinearMap.mul ℤ ℤ d
  have hi : I ≤ J.map f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨u x, Submodule.subset_span (Set.mem_range_self x), (hu x).symm⟩
  obtain ⟨a, ha, he'⟩ := hi (Submodule.IsPrincipal.generator_mem I)
  have : a = 1 := mul_left_cancel₀ hd (show d * a = d * 1 by rw [mul_one]; exact he')
  exact this ▸ ha

theorem circuit_generation (M S : Submodule ℤ (X → ℤ)) (h : Saturated M)
    (A : Finset X) (hg : ∀ B ⊆ A, Circuit M B → onSet M B ≤ S) :
    onSet M A ≤ S := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro z hz
    by_cases he : z = 0
    · rw [he]
      exact S.zero_mem
    by_cases hc : Circuit M A
    · exact hg A (by rfl) hc hz
    obtain ⟨B, hB, y, hy, hy'⟩ : ∃ B ⊂ A, ∃ y ∈ onSet M B, y ≠ 0 := by
      have hn : ¬ (∀ B ⊂ A, ∀ y ∈ onSet M B, y = 0) := fun hh =>
        hc ⟨⟨z, hz, he⟩, hh⟩
      push Not at hn
      exact hn
    have smaller (U : Finset X) (hU : U ⊂ A) : onSet M U ≤ S :=
      ih U hU (fun V hv => hg V (Finset.Subset.trans hv hU.1))
    obtain ⟨u, hu, h₁⟩ := primitive h hy hy'
    have hu' : u ∈ onSet M A :=
      ⟨hu.1, fun x hx => hu.2 x (fun h => hx (hB.1 h))⟩
    have hx (x : X) : u x • z ∈ S := by
      by_cases ha : x ∈ A
      · have hd := (onSet M A).sub_mem ((onSet M A).smul_mem (u x) hz)
          ((onSet M A).smul_mem (z x) hu')
        have hs := erase_mem hd (x := x) (by simp [mul_comm])
        exact (S.sub_mem_iff_left (S.smul_mem (z x) (smaller B hB hu))).mp
          (smaller _ (Finset.erase_ssubset ha) hs)
      rw [hu'.2 _ ha, zero_smul]
      exact S.zero_mem
    let f := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight z
    have hl : Submodule.span ℤ (Set.range u) ≤ S.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact hx x
    have ho : (1 : ℤ) • z ∈ S := hl h₁
    rwa [one_smul] at ho

end OrderedPhases.Power.Faces
