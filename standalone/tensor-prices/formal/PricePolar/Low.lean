module

public import PricePolar.Normal
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Degree two detects locality and degree three detects quadraticity, including characteristic two. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d : ℕ}

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable (L : ι → G →ₗ[ZMod p] ZMod p)


theorem reconstruct (hs : Function.Injective (LinearMap.pi L)) :
    Reconstruct (fun i => (L i).toAddMonoidHom) := by
  classical
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.pi L)
    (LinearMap.ker_eq_bot.mpr hs)
  let e (i : ι) := AddMonoidHom.single (fun _ : ι => ZMod p) i
  refine ⟨fun i => g.toAddMonoidHom.comp (e i),fun x => ?_⟩
  have he : ∑ i, e i (L i x) = LinearMap.pi L x := by
    funext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  change ∑ i, g (e i (L i x)) = x
  rw [← map_sum,he,← LinearMap.comp_apply,hg]
  rfl

variable [Nonempty ι] [Fintype G] [IsDivisibleBy A ℕ]

theorem second_iff (hs : Function.Injective (LinearMap.pi L)) (f : G → A) :
    Local (fun i => axes 2 (L i).toAddMonoidHom) (dd 2 f) ↔
      Local (fun i => (L i).toAddMonoidHom) f := by
  rw [relative_degree (d := 1)]
  constructor
  · rintro ⟨h,hh,hd⟩
    simpa using (local_linear (reconstruct L hs) hd).add hh
  · intro h
    exact ⟨f,h,by rw [sub_self]; exact zero_degree _⟩

theorem third_iff (hs : Function.Injective (LinearMap.pi L)) (f : G → A) :
    Local (fun i => axes 3 (L i).toAddMonoidHom) (dd 3 f) ↔
      ∃ B : G →+ G →+ A, Local (fun i => (L i).toAddMonoidHom) (f - diag B) := by
  rw [relative_degree (d := 2)]
  constructor
  · rintro ⟨h,hh,hd⟩
    obtain ⟨B,hB⟩ := quadratic_form (reconstruct L hs) hd
    refine ⟨B,?_⟩
    convert hB.add hh using 1
    abel
  · rintro ⟨B,hB⟩
    exact ⟨f-diag B,hB,by rw [sub_sub_cancel]; exact degree_diag _⟩

end PhasePrices.Polar
