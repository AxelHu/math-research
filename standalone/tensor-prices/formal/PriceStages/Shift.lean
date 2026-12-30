module

public import PriceStages.Maximum

/-! Translation and restriction of actual representative degrees. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {J : ι → G →+ H} {u : G → UnitAddCircle}


def shift (t : G) (v : G → UnitAddCircle) (x : G) := v (t+x)

theorem shift_eval (t : G) (v : G → UnitAddCircle) (x : Table ℤ G) :
    eval (shift t v) x = eval v (pt ℤ t * x) := by
  induction x using table_ind with
  | point y => rw [← pt_sum,eval_pt,eval_pt]; rfl
  | add _ _ ha hb => rw [map_add,ha,hb,mul_add,map_add]
  | smul c x hx => rw [map_smul,hx,mul_smul_comm,map_smul]

theorem shift_degree (t : G) (hv : DegreeLT n u) : DegreeLT n (shift t u) := by
  intro a v
  rw [shift_eval,← mul_assoc,← pt_sum]
  exact hv _ _

omit [Nonempty ι] in
theorem at_shift (t : G) (hu : AtMost J u n) : AtMost J (shift t u) n := by
  obtain ⟨g,⟨v,hv⟩,hg⟩ := hu
  refine ⟨shift t g,⟨fun i => shift (J i t) (v i),fun x => ?_⟩,?_⟩
  · simp only [shift,hv,map_add]
  · rw [show shift t u - shift t g = shift t (u-g) by rfl]
    exact shift_degree t hg

def tailMap (G : Type*) [AddCommGroup G] (b : ℕ) : (Fin b → G) →+ (Fin (b+1) → G) :=
  AddMonoidHom.mk' (fun v => Fin.cons 0 v) (by
    intro x y
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp)

theorem tail_slot (t : G) (v : Fin b → G) :
    slot G (0 : Fin (b+1)) t + tailMap G b v = Fin.cons t v := by
  funext j
  change Pi.single (M:=fun _ : Fin (b+1) => G) 0 t j + Fin.cons (α:=fun _ : Fin (b+1) => G) 0 v j = _
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

omit [Nonempty ι] in
theorem plug (t : G) {g : (Fin (b+1) → G) → UnitAddCircle}
    (hg : AtMost (fun i => axes (b+1) (J i)) g n) :
    AtMost (fun i => axes b (J i)) (fun v => g (Fin.cons t v)) n := by
  have h : Reads (fun i => axes b (J i)) (tailMap G b)
      (fun i => axes (b+1) (J i)) := by
    intro i
    refine ⟨i,tailMap H b,fun x => ?_⟩
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [axes,tailMap]
  have he : (fun v : Fin b → G => g (Fin.cons t v)) =
      shift (slot G (0 : Fin (b+1)) t) g ∘ tailMap G b := by
    funext v
    simp [shift,tail_slot]
  rw [he]
  exact AtMost.pull _ h (at_shift _ hg)

end PhasePrices.Stages
