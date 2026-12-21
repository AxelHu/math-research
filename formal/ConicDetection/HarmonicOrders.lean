import ConicDetection.Counts

/-!
# The harmonic branch and the 128 orders of a partition

The two harmonicity equations can be tested before normalization.
A binary choice at each internal node of a depth-three binary tree
gives 128 different orders of the two marked quadruples.
-/

namespace ConicDetection.Four.HarmonicOrders

variable {F : Type*} [Field F]

def equation (x y z w : Option F) := bracket w y * bracket z x + bracket w x * bracket z y

def balanced (v : Bool → Bool → Option F) : Prop :=
  equation (v false false) (v false true) (v true false) (v true true) = 0

def toggle (a i : Bool) := if a then !i else i

private theorem toggle_inj (a : Bool) : Function.Injective (toggle a) := by
  cases a <;> unfold Function.Injective <;> decide

theorem balanced_flip (v : Bool → Bool → Option F) (a : Bool) (b : Bool → Bool) :
    balanced (fun i j => v (toggle a i) (toggle (b i) j)) ↔ balanced v := by
  unfold balanced
  apply iff_of_eq
  congr 1
  cases a <;> cases h₀ : b false <;> cases h₁ : b true <;>
    simp [toggle, equation, bracket, h₀, h₁] <;> ring

abbrev Index := Bool × Bool × Bool

def slot : Index → Fin 8
  | (false,false,false) => 0
  | (false,false,true) => 3
  | (false,true,false) => 5
  | (false,true,true) => 6
  | (true,false,false) => 1
  | (true,false,true) => 2
  | (true,true,false) => 4
  | (true,true,true) => 7

theorem slot_bijective : Function.Bijective slot := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

abbrev Choice := Bool × (Bool → Bool) × (Bool → Bool → Bool)

theorem choices : Nat.card Choice = 128 := by
  rw [Nat.card_eq_fintype_card]
  simp [Choice]

def shuffle (u : Choice) (i : Index) : Index :=
  (toggle u.1 i.1, toggle (u.2.1 i.1) i.2.1, toggle (u.2.2 i.1 i.2.1) i.2.2)

theorem shuffle_bijective (u : Choice) : Function.Bijective (shuffle u) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ he
  simp only [shuffle, Prod.mk.injEq] at he
  obtain rfl := toggle_inj _ he.1
  obtain rfl := toggle_inj _ he.2.1
  obtain rfl := toggle_inj _ he.2.2
  rfl

theorem shuffle_injective : Function.Injective shuffle := by
  intro u v he
  have h (x y : Bool) := congrFun he (x,y,false)
  have hz (x : Bool) : toggle x false = x := by cases x <;> rfl
  simp only [shuffle, Prod.mk.injEq, hz] at h
  refine Prod.ext ?_ (Prod.ext (funext fun x => ?_) (funext fun x => funext fun y => ?_))
  · simpa only [hz] using (h false false).1
  · simpa only [hz] using (h x false).2.1
  · exact (h x y).2.2

def paired (p : Fin 8 → Option F) : Prop :=
  ∀ x, balanced (fun i j => p (slot (x,i,j)))

theorem paired_iff (q : Sites F) : paired q.pts ↔ Chart .H q := by
  obtain ⟨a,b,c,d,e⟩ := q
  simp only [paired, Bool.forall_bool, balanced, equation, slot, Sites.pts, Sites.aff, Chart]
  change (equation none (some a) (some c) (some d) = 0 ∧
    equation (some 0) (some 1) (some b) (some e) = 0) ↔ _
  simp only [equation, bracket, first, second]
  constructor <;> rintro ⟨h,k⟩ <;> constructor
  · linear_combination -h
  · linear_combination k
  · linear_combination -h
  · linear_combination k

variable [DecidableEq F]

private theorem bracket_change (g : Frame F) (x y : Option F) :
    g.scale x * g.scale y * bracket (g.act x) (g.act y) = g.det * bracket x y := by
  have he : g.det * bracket x y = g.bot x * g.top y - g.top x * g.bot y := by
    simp only [Frame.det, bracket, Frame.top, Frame.bot]
    ring
  rw [he, g.top_eq, g.bot_eq, g.top_eq, g.bot_eq]
  simp only [bracket]
  ring

private theorem equation_change (g : Frame F) (hg : g.det ≠ 0) (x y z w : Option F) :
    equation (g.act x) (g.act y) (g.act z) (g.act w) = 0 ↔ equation x y z w = 0 := by
  have he : g.scale x * g.scale y * g.scale z * g.scale w *
      equation (g.act x) (g.act y) (g.act z) (g.act w) = g.det ^ 2 * equation x y z w := by
    simp only [equation]
    calc
      _ = (g.scale w * g.scale y * bracket (g.act w) (g.act y)) *
            (g.scale z * g.scale x * bracket (g.act z) (g.act x)) +
          (g.scale w * g.scale x * bracket (g.act w) (g.act x)) *
            (g.scale z * g.scale y * bracket (g.act z) (g.act y)) := by ring
      _ = _ := by simp only [bracket_change]; ring
  simpa [g.scale_ne hg, hg] using (congrArg (· = 0) he).to_iff

theorem paired_chart (p : Ordering8 F) : paired p ↔ Chart .H (cross p) := by
  rw [← paired_iff, (cross_sites p.injective).1]
  have hg := normalization_det (p.injective.ne (by decide : (0 : Fin 8) ≠ 1))
    (p.injective.ne (by decide : (0 : Fin 8) ≠ 2)) (p.injective.ne (by decide : (1 : Fin 8) ≠ 2))
  simp only [paired, balanced, Function.comp_apply, equation_change _ hg]


noncomputable def move (u : Choice) : Equiv.Perm (Fin 8) :=
  let e := Equiv.ofBijective slot slot_bijective
  (e.symm.trans (Equiv.ofBijective _ (shuffle_bijective u))).trans e

theorem move_slot (u : Choice) (i : Index) : move u (slot i) = slot (shuffle u i) := by
  let e := Equiv.ofBijective slot slot_bijective
  change slot (shuffle u (e.symm (e i))) = _
  rw [e.symm_apply_apply]

noncomputable def arrange (p : Marked .H F) (u : Choice) : Marked .H F := by
  let t : Ordering8 F := (move u).toEmbedding.trans p.val
  refine ⟨t,(paired_chart t).mp ?_⟩
  intro x
  change balanced (fun i j => p.val (move u (slot (x,i,j))))
  simp only [move_slot, shuffle]
  exact (balanced_flip _ (u.2.1 x) (u.2.2 x)).mpr
    ((paired_chart p.val).mpr p.property (toggle u.1 x))

theorem arrange_injective (p : Marked .H F) : Function.Injective (arrange p) := by
  intro u v he
  apply shuffle_injective
  funext i
  have hi : p.val (move u (slot i)) = p.val (move v (slot i)) :=
    DFunLike.congr_fun (congrArg Subtype.val he) (slot i)
  rw [move_slot, move_slot] at hi
  exact slot_bijective.1 (p.val.injective hi)

theorem arrange_image (p : Marked .H F) (u : Choice) :
    Finset.univ.image (arrange p u).val = Finset.univ.image p.val := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨move u i, rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(move u).symm i, congrArg p.val ((move u).apply_symm_apply i)⟩

end ConicDetection.Four.HarmonicOrders
