module

public import PriceStages.Iff

/-! The finite and infinite alternatives for a given input. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m


section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {J : ι → G →+ H} {u : G → UnitAddCircle}

theorem zero_iff (hu : AtMost J u 0) : Local J u := by
  obtain ⟨g,hg,hd⟩ := hu
  have hc : u-g = fun _ => (u-g) 0 := by
    funext x
    have he := hd 0 (fun _ : Fin 1 => x)
    change eval (u-g) (pt ℤ (0:G) * ∏ _ : Fin 1, step ℤ x) = 0 at he
    rw [pt_zero,one_mul,Fin.prod_univ_one,step] at he
    rw [← pt_zero,map_sub,eval_pt,eval_pt] at he
    exact sub_eq_zero.mp he
  have hl : Local J (u-g) := by rw [hc]; exact Local.const _
  simpa using hl.add hg

theorem attained (hu : ∃ n, AtMost J u n) : ∃ n, Height J u n := by
  refine ⟨Nat.find hu,Nat.find_spec hu,?_,?_⟩
  · intro he
    exact zero_iff (he ▸ Nat.find_spec hu)
  · intro t g hg ht
    exact Nat.find_min' hu ⟨g,hg,ht⟩

omit [Nonempty ι] in
theorem Height_eq {l : ℕ} (h : Height J u n) (g : Height J u l) : n = l :=
  le_antisymm (h.minimal g.1) (g.minimal h.1)

end

theorem dichotomy (ha : Fintype.card K = p^a)
    (hL : Function.Injective (fun x i => L i x)) (f : (Fin m → V) → UnitAddCircle) :
    (∃ h, Profile U f h ∧ Staircase p a m h) ∨
      ∀ j, 0 < j → ∀ n, ¬ AtMost (fun i => axes j (U i)) (dd j f) n := by
  obtain ⟨s,hs⟩ := card_letter V m ha
  by_cases h : ∃ n, AtMost U f n
  · have grid (j : ℕ) : ∃ n, Height (fun i => axes j (U i)) (dd j f) n := by
      obtain ⟨n,hn⟩ := h
      exact attained ⟨n,original_to_joint j hn⟩
    choose w hw using grid
    have H : Profile U f w := fun j _ => hw j
    exact Or.inl ⟨w,H,_,necessary ha hL H⟩
  · exact Or.inr fun j hj n hn => h ((joint_finite_iff hs hj).mp ⟨n,hn⟩)

end PhasePrices.Stages
