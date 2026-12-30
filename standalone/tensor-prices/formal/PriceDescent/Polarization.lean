module

public import PriceDescent.Uniform

/-! Repeated slots and detecting the degree of a joint difference. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {d n : ℕ}
variable {R K : Type*} [CommRing R] [Field K]
variable {I : Type*} [Fintype I]

/-- Several factors may share a slot. Only surjectivity is needed for
the inclusion-exclusion map to return the original product. -/
theorem polar_onto (u : I → Fin d) (hu : Function.Surjective u)
    (x : I → Table R G) (hx : ∀ i, x i ∈ aug R G) :
    polar R d (∏ i, push R (slot G (u i)) (x i)) = ∏ i, x i := by
  rw [polar_apply,sum_eq_single ∅]
  · simp only [map_prod,push_push,remain_slot,notMem_empty,ite_false,
      push_id_apply,card_empty,pow_zero,one_mul]
  · intro s _ hs
    obtain ⟨j,hj⟩ := Finset.ne_empty_iff_nonempty.mp hs
    obtain ⟨i,rfl⟩ := hu j
    apply mul_eq_zero_of_right
    rw [map_prod]
    apply prod_eq_zero (mem_univ i)
    rw [push_push,remain_slot,ite_eq_left hj,mem_aug.mp (hx i)]
  · simp

theorem pairing_dd (e : R →+* K) (f : G → K) (x : Table R (Fin d → G)) :
    pairing e (dd d f) x = pairing e f (polar R d x) := by
  induction x using table_ind with
  | point v =>
    have hv : pt R v = mapRingHom _ (Int.castRingHom R) (pt ℤ v) := by
      rw [pt,pt,mapRingHom_single,map_one]
    rw [hv,pairing_int,← polar_change,pairing_int,eval_dd]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul c x hx => rw [pairing_scale,polar_scale,pairing_scale,hx]

theorem dd_homogeneous (f : G → K) (u : G →+ G) (a : K)
    (hu : ∀ v, f (u v) = a * f v) (x : Fin d → G) :
    dd d f (axes d u x) = a * dd d f x := by
  have ht := eval_homogeneous f u a hu (∏ i, step ℤ (x i))
  rw [map_prod] at ht
  simp only [push_step] at ht
  exact ht

theorem degree_dd {A : Type*} [AddCommGroup A] {f : G → A} (hf : DegreeLT (n+1) f) :
    DegreeLT (n+1) (dd d f) := by
  apply (degree_iff _).mpr
  intro x hx
  rw [eval_dd]
  apply (degree_iff _).mp hf
  rw [polar_apply]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (push_power _ hx)

theorem axes_comp {G' : Type*} [AddCommGroup G'] (L : G →+ H) (u : G' →+ G) :
    (axes d L).comp (axes d u) = axes d (L.comp u) := rfl

/-- An exact certificate for the degree of a joint phase. Its lift may
have higher augmentation order than the number of slots. -/
theorem joint_obstruction {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G]
    {J : Type*} [Fintype J] (L : J → G →+ H) (f : G → K)
    (hn : 0 < n) {z : Table (WittVector p K) (Fin d → G)}
    (hz : z ∈ aug (WittVector p K) (Fin d → G) ^ n)
    (hb : ∀ i, push (WittVector p K) (axes d (L i)) z = 0)
    (hu : ∀ a : K, ∃ u : G →+ G, (∀ v, f (u v) = a * f v) ∧
      ∀ i, ∃ b : H →+ H, (L i).comp u = b.comp (L i))
    (h : pairing WittVector.constantCoeff f (polar (WittVector p K) d z) ≠ 0)
    (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    ¬ ∃ g, Local (fun i => axes d (L i)) g ∧ DegreeLT n (dd d (ψ ∘ f)-g) := by
  have he : dd d (ψ ∘ f) = ψ ∘ dd d f := funext fun _ => eval_character ψ _ _
  rw [he]
  refine witt_no_lower_degree_of_homogeneous _ _ hn hz ?_ ?_ ψ hψ
  · intro a
    obtain ⟨u,heq,hb'⟩ := hu a
    refine ⟨axes d u,dd_homogeneous f u a heq,fun i => ?_⟩
    obtain ⟨b,hb''⟩ := hb' i
    rw [axes_comp,hb'',← axes_comp,← push_push,hb,map_zero]
  · rwa [pairing_dd]

theorem nonlocal_of_no_representative {J : Type*} [Fintype J] {A : Type*}
    [AddCommGroup A] {L : J → G →+ H} {f : G → A}
    (h : ¬ ∃ g, Local L g ∧ DegreeLT n (f-g)) : ¬ Local L f := by
  intro hf
  apply h
  refine ⟨f,hf,fun _ _ => ?_⟩
  rw [eval_minus,LinearMap.sub_apply,sub_self]

end PhasePrices.Polar
