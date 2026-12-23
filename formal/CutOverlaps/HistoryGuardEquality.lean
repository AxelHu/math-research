import CutOverlaps.HistoryGuardWinner

/-! The abstract recursion is evaluated on products of the actual
guarded maps, with every input in the open domain. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

namespace Bundle
variable (X : Bundle q) (F : OpenFamily Ω q.map) {H : Finset (List A)}
    {x y : ℂ}

def maps (H : Finset (List A)) := H.image (fun w => read F (X.pack w))

theorem point (hw : w ∈ X.W) (hu : u ∈ X.W) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    act (read F (X.pack w)) x - act (read F (X.pack u)) y =
      X.G * (shift q w - shift q u) + X.R * (x-y) := by
  rw [apply_read F _ hx,apply_read F _ hy,X.packed hw,X.packed hu,←X.difference hw hu]
  ring

theorem cancel (hw : w ∈ X.W) (hu : u ∈ X.W) (hx : x ∈ Ω)
    (eq : act (read F (X.pack w)) x = act (read F (X.pack u)) x) : w = u := by
  have h := X.point F hw hu hx hx
  rw [eq,sub_self,sub_self,mul_zero,add_zero] at h
  exact X.single hw hu (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left X.positive))

theorem cardinal (sub : H ⊆ X.W) : (X.maps F H).card = H.card := by
  obtain ⟨x,hx⟩ := F.conn.nonempty
  exact Finset.card_image_of_injOn (fun _ hw _ hu eq =>
    X.cancel F (sub hw) (sub hu) hx (congrArg (fun a => act a x) eq))

def run {E : Finset (Function.End Ω)} (l : List ↥E) := act (l.map Subtype.val).prod

theorem run_in {E : Finset (Function.End Ω)} (l : List ↥E) (hx : x ∈ Ω) : run l x ∈ Ω :=
  into _ hx

theorem step {E : Finset (Function.End Ω)} (l : List ↥E) (a : ↥E) (hx : x ∈ Ω) :
    run (a :: l) x = act a.val (run l x) := by
  simp only [run,List.map_cons,List.prod_cons,act_mul _ _ hx,Function.comp_apply]

theorem realizes (sub : H ⊆ X.W)
    (l r : List ↥(X.maps F H)) (same : l.length = r.length) (hx : x ∈ Ω) :
    ∃ δ : ℂ, X.Tail δ ∧ run l x - run r x = X.G * δ := by
  induction l generalizing r with
  | nil =>
    have h : r = [] := List.length_eq_zero_iff.mp same.symm
    exact ⟨0,.zero,by rw [h,sub_self,mul_zero]⟩
  | cons a l ih =>
    cases r with
    | nil => simp at same
    | cons b r =>
      obtain ⟨δ,tail,eq⟩ := ih r (Nat.succ.inj same)
      obtain ⟨w,hw,f⟩ := Finset.mem_image.mp a.property
      obtain ⟨u,hu,g⟩ := Finset.mem_image.mp b.property
      refine ⟨_,.push (sub hw) (sub hu) tail,?_⟩
      rw [step l a hx,step r b hx,←f,←g,X.point F (sub hw) (sub hu)
        (run_in _ hx) (run_in _ hx),eq]
      ring

end Bundle

end CutOverlaps.History.Sets.Guard
