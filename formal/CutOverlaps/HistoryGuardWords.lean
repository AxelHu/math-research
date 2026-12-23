import CutOverlaps.HistoryGuardEquality

/-! An empty collision set forces pointwise injectivity of every
equal-length list of the selected actual maps. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

namespace Bundle
variable (X : Bundle q) (F : OpenFamily Ω q.map) {H : Finset (List A)}
    {x y : ℂ}

theorem lists (sub : H ⊆ X.W) (done : X.fits ∅ H)
    (l r : List ↥(X.maps F H)) (same : l.length = r.length) (hx : x ∈ Ω)
    (eq : run l x = run r x) : l = r := by
  induction l generalizing r with
  | nil => exact (List.length_eq_zero_iff.mp same.symm).symm
  | cons a l ih =>
    cases r with
    | nil => simp at same
    | cons b r =>
      have len := Nat.succ.inj same
      obtain ⟨δ,tail,e⟩ := X.realizes F sub l r len hx
      obtain ⟨w,hw,f⟩ := Finset.mem_image.mp a.property
      obtain ⟨u,hu,g⟩ := Finset.mem_image.mp b.property
      rw [step l a hx,step r b hx,←f,←g] at eq
      have h := X.point F (sub hw) (sub hu) (run_in l hx) (run_in r hx)
      rw [eq,sub_self,e] at h
      have zero : shift q w - shift q u + X.R * δ = 0 := by
        apply (mul_eq_zero.mp (show X.G * (shift q w - shift q u + X.R * δ) = 0 by
          rw [mul_add,mul_left_comm X.G X.R]
          exact h.symm)).resolve_left X.positive
      have id : w = u := by
        by_contra diff
        exact done w hw u hu diff ⟨δ,tail,zero⟩
      subst u
      have head : a = b := Subtype.ext (f.symm.trans g)
      rw [sub_self,zero_add] at zero
      rw [(mul_eq_zero.mp zero).resolve_left X.slope_ne,mul_zero] at e
      rw [head,ih r len (sub_eq_zero.mp e)]

theorem free (sub : H ⊆ X.W) (done : X.fits ∅ H) (n : ℕ) :
    Function.Injective (fun w : Word ↥(X.maps F H) n => (List.ofFn fun i => (w i).val).prod) := by
  obtain ⟨x,hx⟩ := F.conn.nonempty
  intro w u eq
  apply List.ofFn_injective
  apply X.lists F sub done _ _ (by simp) hx
  unfold run
  rw [List.map_ofFn,List.map_ofFn]
  exact congrArg (fun a => act a x) eq

theorem moving (sub : H ⊆ X.W) (many : 1 < H.card) : ∀ x ∈ Ω,
    ∃ a ∈ X.maps F H, act a x ≠ x := by
  obtain ⟨w,hw,u,hu,ne⟩ := Finset.one_lt_card.mp many
  intro x hx
  by_contra! all
  apply ne
  exact X.cancel F (sub hw) (sub hu) hx ((all _ (Finset.mem_image_of_mem _ hw)).trans
    (all _ (Finset.mem_image_of_mem _ hu)).symm)

theorem chosen {D : ℝ} (sub : H ⊆ X.W) (many : 1 < H.card) (done : X.fits ∅ H)
    (turn : D = 2 → X.R.im ≠ 0) : Chosen (X.maps F H) D := by
  have live := Finset.card_pos.mp (Nat.zero_lt_of_lt many)
  refine ⟨live.image _,X.free F sub done,X.moving F sub many,?_⟩
  intro plane
  obtain ⟨w,hw⟩ := live
  have regular : (lin q (X.pack w)).im ≠ 0 := by rw [X.packed (sub hw)]; exact turn plane
  have nonempty : X.pack w ≠ [] := by
    intro eq
    rw [eq,lin_nil] at regular
    exact regular rfl
  obtain ⟨p,hp,fix⟩ := (F.fixed_point _ nonempty).1.exists
  exact Chosen.nonreal_letter (read F (X.pack w)) (Finset.mem_image_of_mem _ hw)
    hp ((read_word F _ hp).trans fix) (by rw [read_der F _ hp]; exact regular)

end Bundle

end CutOverlaps.History.Sets.Guard
