module

public import PricePolar.Characters

/-! Locality of a joint difference characterizes degree modulo local phases. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d : ℕ}


/-- A phase is written additively. The product in the integral group ring
expands to the alternating sum over the vertices of the cube. -/
def dd (d : ℕ) (f : G → A) (v : Fin d → G) : A :=
  eval f (∏ i, step ℤ (v i))

def DegreeLT (d : ℕ) (f : G → A) : Prop :=
  ∀ (a : G) (v : Fin d → G), eval f (pt ℤ a * ∏ i, step ℤ (v i)) = 0

theorem eval_dd (d : ℕ) (f : G → A) (z : Table ℤ (Fin d → G)) :
    eval (dd d f) z = eval f (polar ℤ d z) := by
  have he : eval (dd d f) = (eval f).comp (polar ℤ d).toIntLinearMap := by
    apply eval_ext
    intro x
    change eval f (polar ℤ d (pt ℤ x)) = _
    rw [polar_pt]
    rfl
  rw [he]
  rfl

theorem eval_minus (f g : G → A) : eval (f-g) = eval f - eval g := by
  apply eval_ext
  intro x
  simp

theorem degree_iff (f : G → A) :
    DegreeLT (d+1) f ↔ ∀ x ∈ aug ℤ G ^ (d+1), eval f x = 0 := by
  constructor
  · intro hf x hx
    refine power_ind d (P := fun z => eval f z = 0) ?_ ?_ ?_ hx
    · intro x y h k
      rw [map_add,h,k,add_zero]
    · intro a x h
      rw [map_smul,h,smul_zero]
    · intro v
      simpa only [pt_zero,one_mul] using hf 0 v
  · intro h a v
    exact h _ (Ideal.mul_mem_left _ _ (steps_pow _))

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable [Nonempty ι] [Fintype G] [IsDivisibleBy A ℕ]

theorem relative_degree (L : ι → G →ₗ[ZMod p] ZMod p) (f : G → A) :
    Local (fun i => axes (d+1) (L i).toAddMonoidHom) (dd (d+1) f) ↔
      ∃ h : G → A, Local (fun i => (L i).toAddMonoidHom) h ∧ DegreeLT (d+1) (f-h) := by
  let r := observe (fun i => (L i).toAddMonoidHom)
  let S := (aug ℤ G ^ (d+1)).restrictScalars ℤ
  constructor
  · intro h
    have hk : (r.comp S.subtype).ker ≤ ((eval f).comp S.subtype).ker := by
      intro x hx
      have hn : ∀ i, push ℤ (L i).toAddMonoidHom x.val = 0 :=
        fun i => congrFun (LinearMap.mem_ker.mp hx) i
      obtain ⟨z,hz,he⟩ := integral_split L
        (show x.val ∈ aug ℤ G ^ (d+1) from x.property) hn
      change eval f x.val = 0
      rw [← he,← eval_dd]
      exact observe_kills_local h z hz
    obtain ⟨u,hu⟩ := OrderedPhases.extend _ _ hk
    let g := fun a : G => u (r (pt ℤ a))
    have hg : eval g = u.comp r := eval_ext (fun _ => rfl)
    refine ⟨g,local_of_kills ?_,(degree_iff _).mpr ?_⟩
    · intro x hx
      have he : r x = 0 := funext hx
      rw [hg,LinearMap.comp_apply,he,map_zero]
    · intro x hx
      rw [eval_minus,hg,LinearMap.sub_apply,sub_eq_zero]
      exact (hu ⟨x,hx⟩).symm
  · rintro ⟨h,hh,hd⟩
    apply local_of_kills
    intro z hz
    have hobs (i : ι) : push ℤ (L i).toAddMonoidHom (polar ℤ (d+1) z) = 0 := by
      rw [polar_push,hz,map_zero]
    have he := (degree_iff _).mp hd _ (polar_mem z)
    rw [eval_minus,LinearMap.sub_apply,observe_kills_local hh _ hobs,sub_zero] at he
    rw [eval_dd,he]

end PhasePrices.Polar
