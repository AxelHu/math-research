import CutOverlaps.HistorySetsFree

/-! Pairwise disjoint images of the original compact attractor
give equal-length freeness, without changing coordinates. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

def Separate (K : Set ℂ) (E : Finset (Function.End Ω)) :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ x ∈ K, ∀ y ∈ K, act a x = act b y → a = b

theorem Core.fixed (c : Core F K) (ha : a ∈ level F n) (hn : 0 < n)
    (hx : x ∈ Ω) (fix : act a x = x) : x ∈ K := by
  obtain ⟨w,rfl,rfl⟩ := (mem_level F).mp ha
  obtain ⟨u,eq⟩ := one_block f (w := w) rfl
  apply Curve.fixed_curve (blocked_family F hn) c.live c.sub
    (F.op.sdiff c.compact.isClosed) u _ hx
  · rwa [eq,←read_word F w hx]
  rw [eq]
  exact c.stable w

omit [Nonempty A] in
theorem product_forward (c : Core F K) (sub : E ⊆ level F n) (l : List ↥E) :
    MapsTo (act (l.map Subtype.val).prod) K K := by
  induction l with
  | nil =>
    intro x hx
    rw [List.map_nil,List.prod_nil,act_one (c.sub hx)]
    exact hx
  | cons i l ih =>
    intro x hx
    rw [List.map_cons,List.prod_cons,act_mul _ _ (c.sub hx)]
    exact c.maps (sub i.property) (ih hx)

omit [Nonempty A] in
theorem Separate.lists (sep : Separate K E) (c : Core F K) (sub : E ⊆ level F n)
    (l r : List ↥E) (length : l.length = r.length)
    (eq : (l.map Subtype.val).prod = (r.map Subtype.val).prod) : l = r := by
  induction l generalizing r with
  | nil => simpa using length.symm
  | cons i l ih =>
    cases r with
    | nil => simp at length
    | cons j r =>
      obtain ⟨z,hz⟩ := c.live
      simp only [List.map_cons,List.prod_cons] at eq
      have last := act_ext.mpr eq (c.sub hz)
      rw [act_mul _ _ (c.sub hz),act_mul _ _ (c.sub hz)] at last
      have head : i = j := Subtype.ext (sep _ i.property _ j.property _
        (product_forward c sub l hz) _ (product_forward c sub r hz) last)
      subst j
      exact congrArg (List.cons i)
        (ih r (Nat.succ.inj length) (left_cancel (sub i.property) eq))

omit [Nonempty A] in
theorem Separate.blocks (sep : Separate K E) (c : Core F K) (sub : E ⊆ level F n) (k : ℕ) :
    Function.Injective (fun w : Word (↥E) k => (List.ofFn fun i => (w i).val).prod) := by
  intro w v eq
  apply List.ofFn_injective
  apply sep.lists c sub
  · simp
  simpa only [List.map_ofFn,Function.comp_def] using eq

theorem Apart.pair (sep : Apart K u v) : Separate K {u,v} := by
  intro a ha b hb x hx y hy same
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact (sep x hx y hy same).elim
  · exact (sep y hy x hx same.symm).elim
  rfl

end CutOverlaps.History.Sets
