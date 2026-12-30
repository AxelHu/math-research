module

public import PriceDescent.Polarization
public import PricePolar.Pullback

/-! The representative degrees of the successive joint differences are
nonincreasing. A finite representative degree bounds the last nonlocal
order. These facts require no choices of bases or coefficient fields. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d r n : ℕ}
variable {L : ι → G →+ H} {f : G → A}

theorem onto_slots (hr : 0 < r) (hle : r ≤ d) :
    ∃ u : Fin d → Fin r, Function.Surjective u := by
  refine ⟨fun i => if h : i.val < r then ⟨i.val,h⟩ else ⟨0,hr⟩,fun j => ?_⟩
  exact ⟨j.castLE hle,by simp⟩

def spreadSlots (G : Type*) [AddCommGroup G] (u : Fin d → Fin r) :
    (Fin d → G) →+ (Fin d → Fin r → G) :=
  AddMonoidHom.mk' (fun x i => slot _ (u i) (x i)) (by
    intro x y
    funext i
    exact map_add _ _ _)

theorem dd_spread (u : Fin d → Fin r) (hu : Function.Surjective u) (f : G → A) :
    dd d f = dd d (dd r f) ∘ spreadSlots G u := by
  funext x
  have hv := polar_onto u hu (fun i => step ℤ (x i)) (fun _ => step_mem _)
  simp only [push_step] at hv
  change eval f (∏ i, step ℤ (x i)) =
    eval (dd r f) (∏ i, step ℤ (slot G (u i) (x i)))
  rw [eval_dd,hv]

theorem local_spread (u : Fin d → Fin r) {g : (Fin r → G) → A}
    (h : Local (fun j => axes r (L j)) g) :
    Local (fun j => axes d (L j)) (dd d g ∘ spreadSlots G u) :=
  dd_local L _ (fun i => slot G (u i)) (fun _ i => slot H (u i))
    (fun j i x => DFunLike.congr_fun (axes_slot (L j) (u i)) x) g h

theorem joint_local_mono (hr : 0 < r) (hle : r ≤ d)
    (h : Local (fun j => axes r (L j)) (dd r f)) :
    Local (fun j => axes d (L j)) (dd d f) := by
  obtain ⟨u,hu⟩ := onto_slots hr hle
  rw [dd_spread u hu]
  exact local_spread u h

theorem joint_mono (hr : 0 < r) (hle : r ≤ d)
    (h : ∃ g, Local (fun j => axes r (L j)) g ∧ DegreeLT n (dd r f-g)) :
    ∃ g, Local (fun j => axes d (L j)) g ∧ DegreeLT n (dd d f-g) := by
  obtain ⟨u,hu⟩ := onto_slots hr hle
  obtain ⟨g,hg,hf⟩ := h
  refine ⟨_,local_spread u hg,?_⟩
  have eq : dd d f - dd d g ∘ spreadSlots G u =
      dd d (dd r f-g) ∘ spreadSlots G u := by
    rw [dd_spread u hu f]
    exact funext fun x => (dd_sub _ _ _).symm
  rw [eq]
  cases n with
  | zero =>
    have he : dd r f - g = 0 := funext fun v => by
      simpa using hf v Fin.elim0
    intro a v
    have hz : dd d (dd r f-g) = 0 := by
      have he' : eval (0 : (Fin r → G) → A) = 0 := eval_ext (fun _ => rfl)
      rw [he]
      funext t
      exact DFunLike.congr_fun he' _
    simp [hz]
  | succ k =>
    apply (degree_iff _).mpr
    intro x hx
    rw [eval_pullback]
    exact (degree_iff _).mp (degree_dd hf) _ (push_power _ hx)

theorem joint_terminal (hr : 0 < r) (hle : r ≤ d)
    (h : ∃ g, Local (fun j => axes r (L j)) g ∧ DegreeLT d (dd r f-g)) :
    Local (fun j => axes d (L j)) (dd d f) := by
  obtain ⟨u,hu⟩ := onto_slots hr hle
  obtain ⟨g,hg,hf⟩ := h
  rw [dd_spread u hu f]
  have he : dd d (dd r f) = dd d g := by
    funext x
    apply sub_eq_zero.mp
    rw [← dd_sub]
    simpa only [dd,pt_zero,one_mul] using hf 0 x
  rw [he]
  exact local_spread u hg

/-- A high joint difference of any local function is still local. -/
theorem local_dd (d : ℕ) (h : Local L f) :
    Local (fun j => axes d (L j)) (dd d f) :=
  dd_local L L (fun _ => AddMonoidHom.id G) (fun _ _ => id)
    (fun _ _ _ => rfl) _ h

theorem original_to_joint (d : ℕ) (h : ∃ g, Local L g ∧ DegreeLT (n+1) (f-g)) :
    ∃ g, Local (fun j => axes d (L j)) g ∧ DegreeLT (n+1) (dd d f-g) := by
  obtain ⟨g,hg,hd⟩ := h
  exact ⟨dd d g,local_dd d hg,by
    rw [show dd d f - dd d g = dd d (f-g) from funext fun v => (dd_sub _ _ v).symm]
    exact degree_dd hd⟩

theorem joint_first [Nonempty ι] :
    (∃ g, Local (fun j => axes 1 (L j)) g ∧ DegreeLT n (dd 1 f-g)) ↔
      ∃ g, Local L g ∧ DegreeLT n (f-g) := by
  constructor
  · rintro ⟨g,⟨h,hh⟩,hd⟩
    let e := AddMonoidHom.mk' (fun v : G => fun _ : Fin 1 => v) (fun _ _ => rfl)
    have hloc : Local L (g ∘ e) :=
      ⟨fun j y => h j (fun _ => y),fun v => hh (e v)⟩
    refine ⟨g ∘ e + (fun _ => f 0),hloc.add (Local.const _),?_⟩
    have he : f - (g ∘ e + fun _ => f 0) = (dd 1 f - g) ∘ e := by
      funext v
      have hv : dd 1 f (e v) = f v - f 0 := by
        rw [dd,Fin.prod_univ_one,step,← pt_zero,map_sub,eval_pt,eval_pt]
        rfl
      simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,hv]
      abel
    rw [he]
    intro a x
    rw [eval_pullback,map_mul,push_pt,map_prod]
    simp only [push_step]
    exact hd _ (fun i => e (x i))
  · rintro ⟨g,hg,hd⟩
    cases n with
    | zero =>
      have he : f = g := funext fun v => sub_eq_zero.mp (by
        simpa using hd v Fin.elim0)
      exact ⟨dd 1 f,local_dd _ (he ▸ hg),fun _ _ => by
        rw [eval_minus,LinearMap.sub_apply,sub_self]⟩
    | succ _ => exact original_to_joint 1 ⟨g,hg,hd⟩

end PhasePrices.Polar
