module

public import PriceDescent.Order

/-! A nonlocal normalized joint difference has degree at least its order.
An affine phase over a jointly injective list is local, by additive
extension into the divisible target. No splitting of the input group
from the product of the observations is required. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {j n r : ℕ}
variable {L : ι → G →+ H} {f : G → A}

theorem DegreeLT.mono {n m : ℕ} (h : DegreeLT n f) (hm : n ≤ m) :
    DegreeLT m f := by
  cases n with
  | zero =>
    have he : f = 0 := funext fun x => by simpa using h x Fin.elim0
    exact he.symm ▸ zero_degree _
  | succ n =>
    intro x v
    exact (degree_iff _).mp h _ (Ideal.pow_le_pow_right hm
      (Ideal.mul_mem_left _ _ (steps_pow _)))

theorem joint_terminal_max (hj : 0 < j)
    (h : ∃ g, Local (fun i => axes j (L i)) g ∧ DegreeLT (n+1) (dd j f-g)) :
    Local (fun i => axes (max j (n+1)) (L i)) (dd (max j (n+1)) f) := by
  obtain ⟨g,hg,hf⟩ := h
  exact joint_terminal hj (le_max_left _ _) ⟨g,hg,hf.mono (le_max_right _ _)⟩

theorem joint_degree_floor (hj : 0 < j)
    (h : ¬ Local (fun i => axes j (L i)) (dd j f))
    (hr : ∃ g, Local (fun i => axes j (L i)) g ∧ DegreeLT (n+1) (dd j f-g)) :
    j ≤ n := by
  by_contra! hlt
  obtain ⟨g,hg,hf⟩ := hr
  exact h (joint_terminal hj le_rfl ⟨g,hg,hf.mono hlt⟩)

theorem joint_nonlocal_lower (hj : 0 < j)
    (h : ¬ Local (fun i => axes j (L i)) (dd j f)) :
    ¬ ∃ g, Local (fun i => axes j (L i)) g ∧ DegreeLT j (dd j f-g) :=
  fun hx => h (joint_terminal hj le_rfl hx)

variable [IsDivisibleBy A ℕ]

theorem local_additive_injective (hL : Function.Injective (fun x i => L i x))
    (b : G →+ A) : Local L b := by
  classical
  let e : G →+ (ι → H) := AddMonoidHom.mk' (fun x i => L i x)
    (fun x y => funext fun i => map_add _ _ _)
  have hk : e.toIntLinearMap.ker ≤ b.toIntLinearMap.ker := by
    intro x hx
    have he : e x = 0 := LinearMap.mem_ker.mp hx
    have hz : x = 0 := hL (he.trans (map_zero e).symm)
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨u,hu⟩ := OrderedPhases.extend _ _ hk
  refine ⟨fun i y => u (Pi.single i y),fun x => ?_⟩
  have h : (∑ i, Pi.single i (L i x)) = e x := by
    ext i
    change (∑ j, Pi.single j (L j x) : ι → H) i = L i x
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← map_sum,h]
  exact (hu x).symm

theorem local_of_degree_two [Nonempty ι]
    (hL : Function.Injective (fun x i => L i x))
    (h : ∃ g, Local L g ∧ DegreeLT 2 (f-g)) : Local L f := by
  obtain ⟨g,hg,hdeg⟩ := h
  obtain ⟨b,hb⟩ := additive_of_degree hdeg
  have hlin : Local L (f-g) := by
    rw [show f-g = (⇑b + fun _ => (f-g) 0) from funext hb]
    exact (local_additive_injective hL b).add (Local.const _)
  simpa only [sub_add_cancel] using hlin.add hg

end PhasePrices.Polar
