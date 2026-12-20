import ConditionalPowers.OriginalReturnDictionary

/-! Pulling an error backwards through an actual neutral return on an
invariant quotient. A quotient estimate is recorded by an explicit
representative in the test space. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Tube (V : Submodule ℝ E) (x y : E) (r : ℝ) : Prop :=
  ∃ v ∈ V, ‖x-y-v‖ ≤ r

theorem Tube.mono {V : Submodule ℝ E} {x y : E} {a b : ℝ}
    (h : Tube V x y a) (le : a ≤ b) : Tube V x y b := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨v,hv,e.trans le⟩

theorem Tube.perturb {V : Submodule ℝ E} {x y x' y' : E} {a b : ℝ}
    (h : Tube V x y a) (hx : dist x x' ≤ b) (hy : dist y y' ≤ b) :
    Tube V x' y' (b+a+b) := by
  obtain ⟨v,hv,e⟩ := h
  rw [dist_comm,dist_eq_norm] at hx
  rw [dist_eq_norm] at hy
  refine ⟨v,hv,?_⟩
  rw [show x'-y'-v = (x'-x) + (x-y-v) + (y-y') by abel]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hx e)) hy)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

def Preserved (V : Submodule ℝ (Space S)) : Prop :=
  ∀ g ∈ component S, ∀ x ∈ V, g x ∈ V

theorem lift_vector (w : Block S) (h : w ∈ neutral S (componentLabel S))
    {V : Submodule ℝ (Space S)} (inv : Preserved S V) {v : Space S} (hv : v ∈ V) :
    ∃ u ∈ V, linear S w.letters u = v := by
  let g := rotation S w.letters
  have hg : g ∈ component S := (neutral_iff S w).mp h
  let u := exp w.time • g.symm v
  have hu : u ∈ V := V.smul_mem _ (inv g⁻¹ ((component S).inv_mem hg) _ hv)
  refine ⟨u,hu,?_⟩
  have e : exp w.time • linear S w.letters u = exp w.time • v := by
    rw [←rotation_apply]
    change g (exp w.time • g.symm v) = exp w.time • v
    rw [map_smul,g.apply_symm_apply]
  have e' := congrArg (fun z : Space S => (exp w.time)⁻¹ • z) e
  simpa only [inv_smul_smul₀ (exp_pos _).ne'] using e'

theorem tube_back (w : Block S) (h : w ∈ neutral S (componentLabel S))
    {V : Submodule ℝ (Space S)} (inv : Preserved S V) {x y : Space S} {r : ℝ}
    (close : Tube V (applyWord S w.letters x) (applyWord S w.letters y) r) :
    Tube V x y (exp w.time * r) := by
  obtain ⟨v,hv,e⟩ := close
  obtain ⟨u,hu,rfl⟩ := lift_vector S w h inv hv
  rw [applyWord,applyWord,add_sub_add_left_eq_sub,←map_sub,←map_sub,
    scaled S w.sync,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at e
  exact ⟨u,hu,e⟩

end ConditionalPowers.OriginalReturnClass
