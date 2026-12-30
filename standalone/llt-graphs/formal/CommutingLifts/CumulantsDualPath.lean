module
public import CommutingLifts.CumulantsDualStep

/-!
# Iterated duality on the entire resolution and its naturality
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cochains
open LinearMap
open scoped Classical

variable {R : Type*} [CommRing R] {s i k : ℕ}
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {C : Cochains R V}

namespace Parameters

def Path (P : Parameters R s) (C : Cochains R V) (a : Covector R V 0) :
    ∀ i, Covector R V i → Prop
  | 0, b => a = b
  | i+1, b => ∃ c, P.Path C a i c ∧ P.Link C i i c b

variable {P : Parameters R s} {a a' : Covector R V 0} {b b' : Covector R V i}

theorem Path.closed (h : P.Path C a i b) (hi : i ≤ s) : P.Closed C i i b := by
  cases i with
  | zero => intro v; rw [C.zero,LinearMap.zero_apply,map_zero]; exact (P.J 0).zero_mem
  | succ j =>
    rw [Path] at h
    obtain ⟨_,_,hl⟩ := h
    exact hl.closed hi

theorem Path.sub (h : P.Path C a i b) (h' : P.Path C a' i b') :
    P.Path C (a-a') i (b-b') := by
  induction i with
  | zero => rw [Path] at *; rw [h,h']
  | succ i ih =>
    rw [Path] at *
    obtain ⟨c,hc,hl⟩ := h
    obtain ⟨c',hc',hl'⟩ := h'
    refine ⟨c-c',ih hc hc',fun v => ?_⟩
    rw [LinearMap.sub_apply,LinearMap.sub_apply,mul_sub,sub_sub_sub_comm]
    exact (P.J i).sub_mem (hl v) (hl' v)

theorem Path.smul (h : P.Path C a i b) (x : R) : P.Path C (x • a) i (x • b) := by
  induction i with
  | zero => rw [Path] at *; rw [h]
  | succ i ih =>
    rw [Path] at *
    obtain ⟨c,hc,hl⟩ := h
    refine ⟨x • c,ih hc,fun v => ?_⟩
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm (P.x i) x,← mul_sub]
    exact (P.J i).mul_mem_left x (hl v)

theorem Path.pull {W : ℕ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]
    {B : Cochains R W} (h : P.Path C a i b) (f : Morph B C) :
    P.Path B (a.comp (f.app 1)) i (b.comp (f.app (i+1))) := by
  induction i with
  | zero => rw [Path] at *; rw [h]
  | succ i ih =>
    rw [Path] at *
    obtain ⟨c,hc,hl⟩ := h
    refine ⟨_,ih hc,fun v => ?_⟩
    rw [comp_apply,comp_apply,← f.sq]
    exact hl _

theorem path_to [∀ j, Module.Projective R (V j)] (hi : i ≤ s) (hb : P.Closed C i i b) :
    ∃ a, P.Path C a i b := by
  induction i with
  | zero => exact ⟨b,rfl⟩
  | succ i ih =>
    obtain ⟨c,hc⟩ := hb.down hi
    obtain ⟨a,ha⟩ := ih (by omega) (hc.prev hi)
    exact ⟨a,c,ha,hc⟩

end Parameters

namespace Resolution

variable {P : Parameters R s} (H : C.Resolution P)
    [∀ j, Module.Projective R (V j)]

include H

theorem path_from (a : Covector R V 0) (hi : i ≤ s) :
    ∃ b, P.Path C a i b := by
  induction i with
  | zero => exact ⟨a,rfl⟩
  | succ i ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    obtain ⟨c,hc⟩ := H.up hi (by omega) (hb.closed (by omega))
    exact ⟨c,b,hb,hc⟩

theorem along (hi : i ≤ s) {a : Covector R V 0} {b : Covector R V i}
    (h : P.Path C a i b) : P.Boundary C 0 0 a ↔ P.Boundary C i i b := by
  induction i with
  | zero => rw [Parameters.Path] at h; rw [h]
  | succ i ih =>
    rw [Parameters.Path] at h
    obtain ⟨c,hc,hl⟩ := h
    exact (ih (by omega) hc).trans (H.connecting hi hl)

theorem path_kernel {a : Covector R V 0} {b : Covector R V s} (h : P.Path C a s b) :
    (∃ g : Covector R V 1, g.comp (C.d 1) = a) ↔ ∀ v, b v ∈ P.J s := by
  have he := H.along le_rfl h
  simp only [Parameters.Boundary,P.base,Submodule.mem_bot,sub_eq_zero,H.trunc,map_zero,sub_zero,
    exists_const] at he
  rw [← he]
  exact exists_congr fun g => ⟨fun e v => (LinearMap.congr_fun e v).symm,
    fun h => LinearMap.ext fun v => (h v).symm⟩

end Resolution
end Cochains

end Cumulants

end
end CommutingLifts
