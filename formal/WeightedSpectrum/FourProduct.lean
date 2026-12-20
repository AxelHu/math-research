import WeightedSpectrum.FourCertificate

/-! Splitting the exact product law at a deterministic time gives a
convolution. Contributions of every spelling in each fibre are retained. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open scoped Classical

def combine (x : Label × Label) : Label :=
  (x.1.1*x.2.1, x.1.2 + x.1.1*x.2.2)

theorem level_split (n m : ℕ) (f : Word → ℝ) :
    ∑ w ∈ level (n+m), f w =
      ∑ u ∈ level n, ∑ v ∈ level m, f (u ++ v) := by
  induction n generalizing f with
  | zero => simp [level]
  | succ n ih =>
    rw [Nat.succ_add, level_step, level_step]
    exact sum_congr rfl (fun e _ => ih (fun w => f (e::w)))

namespace System
variable (S : System) (p : Law)

theorem combine_mem {n m : ℕ} {x : Label × Label}
    (hx : x ∈ (S.products n ×ˢ S.products m)) :
    combine x ∈ S.products (n+m) := by
  obtain ⟨hg,hh⟩ := mem_product.mp hx
  obtain ⟨u,hu,he⟩ := mem_image.mp hg
  obtain ⟨v,hv,hf⟩ := mem_image.mp hh
  exact mem_image.mpr ⟨u ++ v,level_iff.mpr (by
    rw [List.length_append,level_iff.mp hu,level_iff.mp hv]), S.append_label he hf⟩

theorem integrate_products (n : ℕ) (f : Label → ℝ) :
    ∑ g ∈ S.products n, S.reference p n g * f g =
      ∑ w ∈ level n, weight p.prob w * f (S.output w) := by
  have hm : ∀ w ∈ level n, S.output w ∈ S.products n := fun _ hw => mem_image_of_mem _ hw
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun g _ => ?_
  rw [reference, sum_mul]
  exact sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2])

theorem integrate_pair (n m : ℕ) (f : Label → ℝ) :
    ∑ g ∈ S.products (n+m), S.reference p (n+m) g * f g =
      ∑ x ∈ S.products n ×ˢ S.products m,
        S.reference p n x.1 * S.reference p m x.2 * f (combine x) := by
  rw [integrate_products, level_split, sum_product]
  simp only [mul_assoc, ← mul_sum]
  rw [integrate_products]
  refine sum_congr rfl fun u _ => ?_
  rw [integrate_products, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [weight_append, mul_assoc, S.append_label (u:=u) (v:=v) rfl rfl]
  rfl

theorem reference_split {n m : ℕ} {g : Label} (hg : g ∈ S.products (n+m)) :
    S.reference p (n+m) g =
      ∑ x ∈ S.products n ×ˢ S.products m with combine x = g,
        S.reference p n x.1 * S.reference p m x.2 := by
  have he := S.integrate_pair p n m (fun a => if a = g then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos hg] at he
  rw [sum_filter]
  exact he

end System
end WeightedSpectrum.Four
