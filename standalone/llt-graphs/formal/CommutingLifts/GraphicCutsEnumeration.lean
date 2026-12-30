module
public import CommutingLifts.GraphicCutsDistance

/-!
# Cardinality saturation and invariance under changing the elimination order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

/-- The two families of strings agree, with an optional larger width matrix. -/
structure Full {n : ℕ} (d : Bounds (Labels n)) (L : Square (Labels n)) : Prop where
  tight : Tight d
  symm : Sym L
  dominates : ∀ i j, width d i j ≤ L i j
  exactness : ∀ u, Accepted n L u → Directed n d u

variable {n : ℕ} {d : Bounds (Labels n)} {L : Square (Labels n)}

theorem width_sym {V : Type*} (d : Bounds V) : Sym (width d) :=
  fun i j => by simp [width, add_comm]

theorem full_iff (hd : Tight d) (hs : Sym L) (hw : ∀ i j, width d i j ≤ L i j) :
    Full d L ↔ Nat.card {x // Points n d x} = Nat.card (Shift.Index n L) := by
  rw [Nat.card_congr (compression n d hd)]
  constructor
  · intro h
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u =>
      ⟨fun g => contained n d hd u g L hw, h.exactness u⟩)
  intro he
  have sub : {u | Directed n d u} ⊆ {u | Accepted n L u} :=
    fun u g => contained n d hd u g L hw
  let _ := Shift.finiteIndex n L
  have bij := (Nat.bijective_iff_injective_and_card (Set.inclusion sub)).mpr
    ⟨Set.inclusion_injective sub, he⟩
  refine ⟨hd,hs,hw,?_⟩
  intro u hu
  obtain ⟨v,hv⟩ := bij.2 ⟨u,hu⟩
  have h : v.val = u := congrArg Subtype.val hv
  exact h ▸ (show Directed n d v.val from v.property)

theorem Full.covers (h : Full d L) {B : Square (Labels n)} (hb : Canonical n L B) :
    Fits B (width d) :=
  Shift.recover h.symm (width_sym d) h.dominates
    (fun u hu => contained n d h.tight u (h.exactness u hu) _ (fun _ _ => le_rfl))
    hb.1.toTree hb.2 hb.1.fits

theorem Full.next {d : Bounds (Labels (n+1))} {L : Square (Labels (n+1))}
    (h : Full d L) {k : ℕ} (g : legal (width d) k) :
    Full (n := n) (fold d k) (project L k) := by
  refine ⟨h.tight.fold g, h.symm.project k, ?_, ?_⟩
  · intro i j
    apply le_trans (width_fold h.tight g i j).1
    exact min_le_min (h.dominates _ _)
      (Nat.sub_le_sub_right (Nat.add_le_add (h.dominates _ _) (h.dominates _ _)) _)
  · intro u hu
    have e := h.exactness (k,u) ⟨fun i => (g i).trans (h.dominates _ _),hu⟩
    exact e.2

def normalCounts (hs : Sym L) :
    Shift.Index n L ≃ {B // Canonical n L B} := by
  let f : Shift.Index n L → {B // Canonical n L B} := fun u =>
    ⟨Shift.shape hs u, (Shift.shape_spec hs u).1, Reads.base_zero n _ _ (Shift.shape_spec hs u).2⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v he
    have e : Shift.shape hs u = Shift.shape hs v := congrArg Subtype.val he
    refine Subtype.ext (reads_once n _ _ _ (Shift.shape_spec hs u).2 ?_)
    rw [e]
    exact (Shift.shape_spec hs v).2
  · rintro ⟨B,hb,hr⟩
    obtain ⟨u,hu⟩ := GraphicCuts.read n B hb.toTree hr
    let v : Shift.Index n L := ⟨u,eligible n L B u hs hb.toTree hb.fits hu⟩
    obtain ⟨hn,hv⟩ := Shift.shape_spec hs v
    exact ⟨v,Subtype.ext (unique_normal n L u hs _ _ hn hb hv hu)⟩

variable {V : Type*}

def relabel {R : Type*} (e : Equiv.Perm V) (a : V → V → R) : V → V → R :=
  fun i j => a (e i) (e j)

theorem relabel_back {R : Type*} (e : Equiv.Perm V) (a : V → V → R) :
    relabel e.symm (relabel e a) = a := by
  funext i j
  simp [relabel]

theorem Normal.relabel {B L : Square V} (h : Normal B L) (e : Equiv.Perm V) :
    Normal (GraphicCuts.relabel e B) (GraphicCuts.relabel e L) := by
  refine ⟨⟨fun i j => h.symm _ _, fun i j k => h.fork _ _ _⟩, fun i j => h.fits _ _, ?_⟩
  intro s hs f hf i j hi
  have he : ∀ x y, s ≤ B x y → distance B x y = L x y →
      (f (e.symm x) ↔ f (e.symm y)) := by
    intro x y
    simpa only [distance, GraphicCuts.relabel, Equiv.apply_symm_apply] using
      hf (e.symm x) (e.symm y)
  simpa only [Equiv.symm_apply_apply] using h.linked s hs _ he (e i) (e j) hi

def changeNormal (e : Equiv.Perm (Labels n)) (he : e (base n) = base n)
    (L : Square (Labels n)) :
    {B // Canonical n L B} ≃ {B // Canonical n (relabel e L) B} where
  toFun x := ⟨relabel e x.val, x.property.1.relabel e, by
    simp only [relabel, he, x.property.2]⟩
  invFun x := ⟨relabel e.symm x.val, by
    simpa only [relabel_back] using x.property.1.relabel e.symm, by
    simp only [relabel, e.symm_apply_eq.mpr he.symm, x.property.2]⟩
  left_inv x := Subtype.ext (relabel_back e _)
  right_inv x := Subtype.ext (relabel_back e.symm _)

def changePoint (e : Equiv.Perm (Labels n)) (he : e (base n) = base n)
    (d : Bounds (Labels n)) :
    {x // Points n d x} ≃ {x // Points n (relabel e d) x} where
  toFun x := ⟨x.val ∘ e, fun i j => x.property.1 _ _, by simp [he,x.property.2]⟩
  invFun x := ⟨x.val ∘ e.symm, fun i j => by
    simpa only [Function.comp_apply, relabel, Equiv.apply_symm_apply] using
      x.property.1 (e.symm i) (e.symm j), by simp [e.symm_apply_eq.mpr he.symm,x.property.2]⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (e.apply_symm_apply i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.val (e.symm_apply_apply i))

theorem Full.change (h : Full d L) (e : Equiv.Perm (Labels n)) (he : e (base n) = base n) :
    Full (n := n) (relabel e d) (relabel e L) := by
  have hd : Tight (relabel e d) :=
    ⟨fun i => h.tight.diag _,fun i j k => h.tight.tri _ _ _⟩
  have hs : Sym (relabel e L) := fun i j => h.symm _ _
  apply (full_iff hd hs (fun i j => h.dominates _ _)).mpr
  rw [← Nat.card_congr (changePoint e he d), (full_iff h.tight h.symm h.dominates).mp h]
  exact Nat.card_congr ((normalCounts h.symm).trans
    ((changeNormal e he L).trans (normalCounts hs).symm))

end GraphicCuts

end
end CommutingLifts
