module

public import OrderedFaces.Gauge

@[expose] public section

/-!
# Testing just one free phase on each circuit

On deleting any one row of a circuit, every phase assignment on
the other rows extends to a product of local factors. Thus one can
move all the residual phase to a prescribed row, even on a circuit
in which its primitive coefficient has absolute value greater than one.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X J D : Type} [Fintype X] [DecidableEq X] [Fintype J]
  (L : J → X → D)

def pulse (a : X) (z : Circle) (x : X) := if x = a then z else 1

def OneRow (A : Face X) (a : X) (θ : ℝ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (z : I → Circle),
    joint L (fun _ : I => flat A) (fun i => pulse a (z i)) ≤
      ∏ i, value L (flat A) (pulse a (z i)) ^ θ

variable [DecidableEq D]

theorem interpolate (A : Finset X) (ha : ∀ z ∈ onSet (relations L) A, z = 0)
    (q : X → Circle) : ∃ v : J → D → Circle, ∀ x ∈ A, q x = ∏ j, v j (L j x) := by
  classical
  let S := onSet ⊤ A
  let r := (eval (incidence L)).comp S.subtype
  let b := (eval (angle ∘ q)).comp S.subtype
  have hk : r.ker ≤ b.ker := by
    intro z hz
    have h : z.val ∈ onSet (relations L) A := ⟨hz, z.property.2⟩
    change eval (angle ∘ q) z.val = 0
    rw [ha _ h, map_zero]
  obtain ⟨f, hf⟩ := extend r b hk
  refine ⟨fun j d => (f (Pi.single j (Pi.single d 1))).toCircle, fun x hx => ?_⟩
  have hs : Pi.single x (1 : ℤ) ∈ S := by
    refine ⟨Submodule.mem_top, fun y hy => ?_⟩
    exact Pi.single_eq_of_ne (show y ≠ x from fun h => hy (h.symm ▸ hx)) _
  have h : f (incidence L x) = angle (q x) := by
    simpa only [r, b, LinearMap.comp_apply, Submodule.subtype_apply,
      eval_single, Function.comp_apply] using hf ⟨_, hs⟩
  rw [← exp_sum, ← map_sum]
  change q x = (f (∑ j, Pi.single j (incidence L x j))).toCircle
  rw [Finset.univ_sum_single, h, exp_angle]

theorem concentrate {A : Face X} (hc : Circuit (relations L) A.val)
    {a : X} (ha : a ∈ A.val) (q : X → Circle) :
    ∃ z, Equivalent L (flat A) q (pulse a z) := by
  obtain ⟨v, hv⟩ := interpolate L _ (hc.2 _ (Finset.erase_ssubset ha)) q
  refine ⟨q a / ∏ j, v j (L j a), v, fun x hx => ?_⟩
  by_cases h : x = a
  · simp [pulse, h]
  have hm : x ∈ A.val := by
    by_contra hh
    exact hx (by simp [flat, hh])
  rw [pulse, ite_eq_right h, one_mul]
  exact hv x (Finset.mem_erase.mpr ⟨h, hm⟩)

theorem one_iff {A : Face X} (hc : Circuit (relations L) A.val)
    {a : X} (ha : a ∈ A.val) (θ : ℝ) :
    Transfer.OnLaw L (flat A) θ ↔ OneRow L A a θ := by
  refine ⟨fun h I _ _ z => h I (fun i => pulse a (z i)), fun h => ?_⟩
  intro I _ _ q
  choose z hz using fun i => concentrate L hc ha (q i)
  rw [equivalent_joint (ν := fun _ => flat A) hz]
  simpa only [fun i => (hz i).equal] using h I z

theorem one_row_criterion [Nonempty J] :
    Unrestricted L ↔ ∀ A : Face X, Circuit (relations L) A.val →
      ∃ a ∈ A.val, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ OneRow L A a t := by
  rw [circuits_iff]
  refine ⟨fun h A hc => ?_, fun h A hc => ?_⟩
  · obtain ⟨a, ha⟩ := A.property
    obtain ⟨t, ht, hu, hb⟩ := h A hc
    exact ⟨a, ha, t, ht, hu, (one_iff L hc ha t).mp hb⟩
  obtain ⟨a, ha, t, ht, hu, hb⟩ := h A hc
  exact ⟨t, ht, hu, (one_iff L hc ha t).mpr hb⟩

end OrderedPhases.Power.Faces
