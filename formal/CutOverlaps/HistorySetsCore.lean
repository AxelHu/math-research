import CutOverlaps.HistorySetsAttractor

/-! The invariant compact core, viewed at all original lengths.
A map in a level has exactly the analyticity and injectivity
of any spelling, with the same derivative on the open domain. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


structure Core (F : OpenFamily Ω f) (K : Set ℂ) : Prop where
  compact : IsCompact K
  live : K.Nonempty
  sub : K ⊆ Ω
  forward : ∀ i, MapsTo (f i) K K
  back : ∀ z ∈ K, ∃ i, ∃ x ∈ K, f i x = z

variable (F : OpenFamily Ω f)

theorem core [Finite A] [Nonempty A] (ho : o ∈ Ω) : Core F (attractor f o) where
  compact := compact F ho
  live := nonempty _ _
  sub := inside F ho
  forward := forward F ho
  back := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w 0,_,mem_range_self _,first F ho w⟩

include F in
theorem injective_word (w : List A) : InjOn (RealMultipliers.word f w) Ω := by
  by_cases ne : w = []
  · subst w
    exact injOn_id _
  exact (original_word F ne).1.inj

variable [Fintype A]

theorem inj (ha : a ∈ level F n) : InjOn (act a) Ω := by
  obtain ⟨w,_,rfl⟩ := (mem_level F).mp ha
  intro x hx y hy same
  exact injective_word F w hx hy ((read_word F w hx).symm.trans
    (same.trans (read_word F w hy)))

theorem regular (ha : a ∈ level F n) (hx : x ∈ Ω) : deriv (act a) x ≠ 0 :=
  RealMultipliers.no_critical F.op (hol F ha) (inj F ha) hx

theorem chain (ha : a ∈ level F m) (hb : b ∈ level F n) (hx : x ∈ Ω) :
    deriv (act (a*b)) x = deriv (act a) (act b x) * deriv (act b) x := by
  have eq : act (a*b) =ᶠ[𝓝 x] act a ∘ act b :=
    mem_of_superset (F.op.mem_nhds hx) fun _ hz => act_mul _ _ hz
  rw [eq.deriv_eq]
  exact deriv_comp x (hol F ha _ (into b hx)).differentiableAt (hol F hb _ hx).differentiableAt

theorem letter_mem (i : A) : domainLetter F i ∈ level F 1 :=
  (mem_level F).mpr ⟨[i],rfl,by simp [read]⟩

theorem one_mem : (1 : Function.End Ω) ∈ level F 0 := by simp [level]

namespace Core
variable {F} (c : Core F K)
include c

omit [Fintype A] in
theorem stable (w : List A) : MapsTo (RealMultipliers.word f w) K K := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (c.forward i).comp ih

theorem maps (ha : a ∈ level F n) : MapsTo (act a) K K := by
  obtain ⟨w,_,rfl⟩ := (mem_level F).mp ha
  intro z hz
  rw [read_word F w (c.sub hz)]
  exact c.stable w hz

theorem preimage (n : ℕ) (hx : x ∈ K) :
    ∃ a ∈ level F n, ∃ y ∈ K, act a y = x := by
  induction n generalizing x with
  | zero => exact ⟨1,one_mem F,x,hx,act_one (c.sub hx)⟩
  | succ n ih =>
    obtain ⟨i,z,hz,rfl⟩ := c.back x hx
    obtain ⟨a,ha,y,hy,rfl⟩ := ih hz
    have mem : domainLetter F i * a ∈ level F (n+1) := by
      rw [Nat.add_comm,level_add]
      exact Finset.mul_mem_mul (letter_mem F i) ha
    refine ⟨_,mem,y,hy,?_⟩
    rw [act_mul _ _ (c.sub hy),Function.comp_apply,at_point _ (c.sub hz)]
    rfl

end Core

end CutOverlaps.History.Sets
