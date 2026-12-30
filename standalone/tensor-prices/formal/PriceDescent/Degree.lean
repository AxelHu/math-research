module

public import PriceDescent.Integral
public import PricePolar.Degree

/-! A degree bound from mixed differences modulo joint local functions. The
order of the difference and the degree of a representative are independent. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] [IsDivisibleBy A ℕ] {n d : ℕ}

/-- A test on integral tables in the augmentation power, including at order zero. -/
theorem representative_iff (L : ι → G →+ H) (f : G → A) :
    (∃ h : G → A, Local L h ∧ DegreeLT n (f-h)) ↔
    ∀ x ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) x = 0) → eval f x = 0 := by
  constructor
  · rintro ⟨h,hl,hd⟩ x hx hb
    have hvan : eval (f-h) x = 0 := by
      cases n with
      | zero =>
        have he : f-h = 0 := by
          funext v
          simpa only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,eval_pt,Pi.zero_apply]
            using hd v (fun j => Fin.elim0 j)
        have hzero : eval (0 : G → A) = 0 := eval_ext (fun _ => rfl)
        rw [he,hzero,LinearMap.zero_apply]
      | succ k => exact (degree_iff _).mp hd _ hx
    rw [eval_minus,LinearMap.sub_apply,observe_kills_local hl x hb,sub_zero] at hvan
    exact hvan
  · intro h
    let T := observe L
    let S := (aug ℤ G ^ n).restrictScalars ℤ
    have hk : (T.comp S.subtype).ker ≤ ((eval f).comp S.subtype).ker := by
      intro x hx
      exact h x.val x.property (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
    obtain ⟨u,hu⟩ := OrderedPhases.extend _ _ hk
    let g := fun a : G => u (T (pt ℤ a))
    have hg : eval g = u.comp T := eval_ext (fun _ => rfl)
    refine ⟨g,local_of_kills ?_,?_⟩
    · intro x hx
      have he : T x = 0 := funext hx
      rw [hg,LinearMap.comp_apply,he,map_zero]
    · intro a v
      rw [eval_minus,hg,LinearMap.sub_apply,sub_eq_zero]
      exact (hu ⟨_,Ideal.mul_mem_left _ _ (steps_pow v)⟩).symm

/-- Integral splitting with target in the specified augmentation power gives
a degree bound for phases whose joint difference is local. -/
theorem relative_degree_of_split (L : ι → G →+ H)
    (hs : ∀ x ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) x = 0) →
      ∃ z : Table ℤ (Fin d → G), (∀ i, push ℤ (axes d (L i)) z = 0) ∧ polar ℤ d z = x)
    (f : G → A) (hf : Local (fun i => axes d (L i)) (dd d f)) :
    ∃ h : G → A, Local L h ∧ DegreeLT n (f-h) := by
  apply (representative_iff L f).mpr
  intro x hx hb
  obtain ⟨z,hz,rfl⟩ := hs x hx hb
  rw [← eval_dd]
  exact observe_kills_local hf z hz

variable {p r : ℕ} [Fact p.Prime] [Fintype G] [Fintype H] [Nonempty ι]

/-- Witt-valued lifts imply the representative bound for an arbitrary
divisible phase group, in particular the additive unit circle. -/
theorem witt_relative_degree (K : Type*) [CommRing K] [CharP K p] (L : ι → G →+ H)
    (hcard : ∃ s : ℕ, Fintype.card G = p^s)
    (hs : ∀ x ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) x = 0) →
      ∃ z : Table (WittVector p K) (Fin (r+1) → G),
        (∀ i, push (WittVector p K) (axes (r+1) (L i)) z = 0) ∧
        polar (WittVector p K) (r+1) z = mapRingHom G (Int.castRingHom (WittVector p K)) x)
    (f : G → A) (hf : Local (fun i => axes (r+1) (L i)) (dd (r+1) f)) :
    ∃ h : G → A, Local L h ∧ DegreeLT n (f-h) :=
  relative_degree_of_split L
    (fun x hx hb => (witt_split_iff K L hcard x).mp (hs x hx hb)) f hf

end PhasePrices.Polar
