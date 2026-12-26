import CommonStates.EndpointEquality
import CutOverlaps.JunctionExamples
import CutOverlaps.JunctionFrames
import CutOverlaps.JunctionMoments
import CutOverlaps.JunctionRecutting
import CutOverlaps.JunctionSupport

/-! A signed cyclic alphabet. The last shift first reverses its own axis. For d = 2 this is the quarter turn and for larger d its sign supplies a coordinate reflection. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Turn (d : ℕ) := Space d ≃ₗᵢ[ℝ] Space d
variable {d : ℕ}

def axis (i : Fin d) : Space d := EuclideanSpace.single i 1

theorem at_axis (i j : Fin d) : axis i j = if j = i then 1 else 0 :=
  PiLp.single_apply _ _ _ _ _

@[simp] theorem axis_norm (i : Fin d) : ‖axis i‖ = 1 := by simp [axis]

theorem spanning (V : Submodule ℝ (Space d)) (h : ∀ i, axis i ∈ V) : V = ⊤ := by
  apply top_unique
  intro x _
  have a := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  rw [←a]
  exact V.sum_mem fun i _ => V.smul_mem _ (by simpa [axis] using h i)

theorem displayed_eq {g h : Turn d} (e : ∀ i, g (axis i) = h (axis i)) : g = h := by
  ext x : 1
  rw [←(EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  exact congrArg ((EuclideanSpace.basisFun (Fin d) ℝ).repr x i • ·)
    (by simpa [axis] using e i)

def flip (i : Fin d) : Turn d :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j => if j = i then
    LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem flip_apply (i : Fin d) (v : Space d) (j : Fin d) :
    flip i v j = if j = i then -v j else v j := by
  by_cases h : j = i <;> simp [flip,LinearIsometryEquiv.piLpCongrRight_apply,h]

theorem flip_axis (i j : Fin d) : flip i (axis j) = if j = i then -axis j else axis j := by
  ext k
  by_cases e : j = i
  · subst i
    simp only [flip_apply,at_axis,if_true,PiLp.neg_apply]
    split <;> simp
  by_cases h : k = j
  · subst k
    simp [flip_apply,at_axis,e]
  simp [flip_apply,at_axis,e,h]

variable [NeZero d]

def perm (s : Fin d) : Turn d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addLeft s)

theorem perm_axis (s i : Fin d) : perm s (axis i) = axis (s+i) :=
  EuclideanSpace.piLpCongrLeft_single _ _ _

def turn (s : Fin d) : Turn d := if s = -1 then perm s * flip s else perm s

theorem move_axis (s i : Fin d) :
    turn s (axis i) = if s = -1 ∧ i = s then -axis (s+i) else axis (s+i) := by
  by_cases e : s = -1
  · rw [turn,if_pos e]
    change perm s (flip s (axis i)) = _
    subst s
    by_cases h : i = -1 <;> simp [flip_axis,h,perm_axis]
  simp [turn,e,perm_axis]

end CutOverlaps.History.Junction.Opposite
end

/-! The two values and their probabilities for a sharp density ceiling. This uses the actual likelihood and both laws, so in particular it rules out absolute continuity in the other direction. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d : ℕ}

structure Separation (μ ν : Measure X) (d : ℕ) : Prop where
  ceiling : μ ≤ (d:ℝ≥0∞) • ν
  reverse : ¬ν ≪ μ
  values : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = 0 ∨ (μ.rnDeriv ν x).toReal = (d:ℝ)
  top : ν.real {x | (μ.rnDeriv ν x).toReal = (d:ℝ)} = (d:ℝ)⁻¹
  zero : ν.real {x | (μ.rnDeriv ν x).toReal = 0} = 1 - (d:ℝ)⁻¹

theorem separation (hd : 2 ≤ d) (dom : μ ≤ (d:ℝ≥0∞) • ν)
    (values : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = 0 ∨ (μ.rnDeriv ν x).toReal = (d:ℝ)) :
    Separation μ ν d := by
  let h (x : X) := (μ.rnDeriv ν x).toReal
  let D := {x | h x = (d:ℝ)}
  have m : MeasurableSet D := measurableSet_eq_fun
    (μ.measurable_rnDeriv ν).ennreal_toReal measurable_const
  have ac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul dom
  have mass : (∫ x, h x ∂ν) = 1 :=
    (Measure.integral_toReal_rnDeriv ac).trans probReal_univ
  have hi : (1:ℝ) < d := by exact_mod_cast hd
  have lo : (0:ℝ) < d := one_pos.trans hi
  have top : ν.real D = (d:ℝ)⁻¹ := by
    have e : h =ᵐ[ν] D.indicator (fun _ => (d:ℝ)) := by
      filter_upwards [values] with x hx
      by_cases hit : x ∈ D
      · rw [indicator_of_mem hit]
        exact hit
      rw [indicator_of_notMem hit]
      exact hx.resolve_right hit
    rw [integral_congr_ae e,integral_indicator_const _ m,smul_eq_mul] at mass
    exact eq_inv_of_mul_eq_one_left mass
  refine ⟨dom,?_,values,top,?_⟩
  · intro back
    have all : h =ᵐ[ν] fun _ => (d:ℝ) := by
      filter_upwards [values,Measure.rnDeriv_pos' back,μ.rnDeriv_lt_top ν] with x hx px fx
      exact hx.resolve_left (ENNReal.toReal_pos px.ne' fx.ne).ne'
    rw [integral_congr_ae all,integral_const,probReal_univ,one_smul] at mass
    exact hi.ne' mass
  have a : {x | h x = 0} =ᵐ[ν] Dᶜ := by
    filter_upwards [values] with x hx
    change (h x = 0) = (¬h x = (d:ℝ))
    exact propext ⟨fun g e => lo.ne (g.symm.trans e),hx.resolve_right⟩
  exact (measureReal_congr a).trans ((measureReal_compl (μ := ν) m).trans (by rw [probReal_univ,top]))

end CutOverlaps.History.Junction.Opposite
end

/-! Coordinate formulae for the cyclic shifts and their signed variant. In dimension two the rotation by one is exactly (x,y) ↦ (−y,x). -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

variable {d : ℕ} [NeZero d]

theorem perm_zero : perm (0:Fin d) = 1 := by
  apply displayed_eq
  intro i
  rw [perm_axis,zero_add]
  rfl

theorem perm_add (s t : Fin d) : perm (s+t) = perm s * perm t := by
  apply displayed_eq
  intro i
  change _ = perm s (perm t (axis i))
  rw [perm_axis,perm_axis,perm_axis,add_assoc]

theorem perm_apply (s : Fin d) (v : Space d) (i : Fin d) :
    perm s v (s+i) = v i := by
  change v ((Equiv.addLeft s).symm ((Equiv.addLeft s) i)) = v i
  rw [Equiv.symm_apply_apply]

theorem minus_one_ne (hd : 2 ≤ d) : (-1:Fin d) ≠ 0 := by
  rw [neg_ne_zero]
  intro h
  have z := congrArg Fin.val h
  rw [Fin.val_one',Nat.mod_eq_of_lt hd,Fin.val_zero] at z
  exact one_ne_zero z

theorem zero_turn (hd : 2 ≤ d) : turn (0:Fin d) = 1 := by
  rw [turn,if_neg (minus_one_ne hd).symm,perm_zero]

theorem turn_at_zero (hd : 2 ≤ d) (s : Fin d) : turn s (axis 0) = axis s := by
  rw [move_axis,if_neg (fun ⟨e,h⟩ => minus_one_ne hd (e.symm.trans h.symm)),add_zero]

theorem turn_inj (hd : 2 ≤ d) : Function.Injective (turn (d := d)) := by
  intro s t eq
  have u : axis s s = axis t s := by rw [←turn_at_zero hd s,←turn_at_zero hd t,eq]
  by_contra h
  simp [at_axis,h] at u

def quarter : Turn 2 := turn 1

theorem quarter_apply (x : Space 2) : quarter x 0 = -x 1 ∧ quarter x 1 = x 0 := by
  rw [quarter,turn,if_pos (show (1:Fin 2) = -1 from by decide)]
  change perm 1 (flip 1 x) 0 = _ ∧ perm 1 (flip 1 x) 1 = _
  constructor
  · have h := perm_apply 1 (flip 1 x) 1
    rw [show (1:Fin 2)+1 = 0 by decide,flip_apply,if_pos rfl] at h
    exact h
  have h := perm_apply 1 (flip 1 x) 0
  rw [add_zero,flip_apply,if_neg (show (0:Fin 2) ≠ 1 by decide)] at h
  exact h

theorem quarter_range : range (turn (d := 2)) = {1,quarter} := by
  ext g
  constructor
  · rintro ⟨s,rfl⟩
    fin_cases s
    · exact Or.inl (zero_turn le_rfl)
    exact Or.inr rfl
  rintro (rfl | h)
  · exact ⟨0,zero_turn le_rfl⟩
  exact ⟨1,Eq.symm (show g = quarter from h)⟩

end CutOverlaps.History.Junction.Opposite
end

/-! Equality in the state count bound determines both densities, before and after splitting the path into two streams. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open CommonStates.Process
variable {A : Type*} [MeasurableSpace A] {p : Law A} {d : ℕ}

theorem extremal (fin : p.active.Finite) (num : p.active.ncard = d)
    (dom : p.μ ≤ (d:ℝ≥0∞) • joint p.μ 0) :
    (Touch.density p).saturated := by
  have pos : (Touch.experiment p).positive = p.active := Touch.atoms p
  have upper := Touch.sup (Nat.cast_nonneg d)
    (show p.μ ≤ ENNReal.ofReal d • joint p.μ 0 from by rwa [ENNReal.ofReal_natCast])
  rw [ENNReal.ofReal_natCast] at upper
  apply (Touch.density p).essSup_eq_iff_saturated.mp
  rw [pos,num]
  change eLpNorm (fun x => (p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) x).toReal)
    ∞ (p.pair.fst.prod p.pair.snd) = d
  rw [Touch.norms]
  refine le_antisymm upper ?_
  have h := Touch.endpoint p
  rwa [Measure.count_apply_finite _ fin,←ncard_eq_toFinset_card _ fin,num] at h

theorem cuts (hd : 2 ≤ d) (fin : p.active.Finite) (num : p.active.ncard = d)
    (dom : p.μ ≤ (d:ℝ≥0∞) • joint p.μ 0) :
    Separation p.pair (p.pair.fst.prod p.pair.snd) d ∧
    Separation p.μ (joint p.μ 0) d := by
  let ν := p.pair.fst.prod p.pair.snd
  have pair : p.pair ≤ (d:ℝ≥0∞) • ν := by
    have h := Measure.map_mono dom (m_cut 0)
    rwa [Measure.map_smul,Touch.split] at h
  have values : ∀ᵐ z ∂ν, (p.pair.rnDeriv ν z).toReal = 0 ∨
      (p.pair.rnDeriv ν z).toReal = (d:ℝ) := by
    have h := extremal fin num dom
    unfold CommonStates.Density.saturated at h
    rw [show (Touch.experiment p).positive = p.active from Touch.atoms p,num] at h
    exact h
  refine ⟨separation hd pair values,separation hd dom ?_⟩
  have mp : MeasurePreserving (cut 0) (joint p.μ 0) ν := ⟨m_cut _,Touch.split p⟩
  filter_upwards [mp.quasiMeasurePreserving.ae values,Touch.identity p] with x hx eq
  rw [←eq]
  exact hx

end CutOverlaps.History.Junction.Opposite
end

/-! Irreducibility. Larger dimensions supply all unsigned shifts and a reflection, while in the plane a quarter turn and any nonzero vector suffice. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

variable {d : ℕ} [NeZero d]

def Fixed (V : Submodule ℝ (Space d)) :=
  ∀ s : Fin d, ∀ x ∈ V, turn s x ∈ V

theorem axis_enough (V : Submodule ℝ (Space d)) (h : Fixed V)
    {i : Fin d} (hi : axis i ∈ V) : V = ⊤ := by
  apply spanning
  intro j
  have a := h (j-i) _ hi
  rw [move_axis,sub_add_cancel] at a
  split at a
  · exact V.neg_mem_iff.mp a
  exact a

theorem not_first (hd : 3 ≤ d) : (1:Fin d) ≠ -1 := by
  intro bad
  have z : (1:Fin d) + 1 = 0 := by
    exact (congrArg (· + 1) bad).trans (neg_add_cancel _)
  have v := congrArg Fin.val z
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < d),
    Fin.val_zero,Nat.mod_eq_of_lt hd] at v
  exact (by decide : (2:ℕ) ≠ 0) v

theorem all_perm (hd : 3 ≤ d) (V : Submodule ℝ (Space d)) (h : Fixed V)
    (s : Fin d) (x : Space d) (hx : x ∈ V) : perm s x ∈ V := by
  have other (t : Fin d) (ht : t ≠ -1) (z : Space d) (hz : z ∈ V) : perm t z ∈ V := by
    have p := h t z hz
    rwa [turn,if_neg ht] at p
  by_cases near : s = -1
  · have ne : s-1 ≠ -1 := by
      intro bad
      have sub : s-1 = s := bad.trans near.symm
      have e : (1:Fin d) = 0 := sub_eq_self.mp sub
      exact minus_one_ne (by omega : 2 ≤ d) (by rw [e,neg_zero])
    rw [←sub_add_cancel s 1,perm_add]
    exact other _ ne _ (other _ (not_first hd) _ hx)
  exact other _ near _ hx

omit [NeZero d] in
theorem isolate (i : Fin d) (x : Space d) :
    x - flip i x = (2 * x i) • axis i := by
  ext j
  by_cases e : j = i
  · subst j
    simp [flip_apply,at_axis,two_mul]
  simp [flip_apply,at_axis,e]

theorem irreducible_large (hd : 3 ≤ d) (V : Submodule ℝ (Space d))
    (h : Fixed V) (x : Space d) (hx : x ∈ V) (nz : x ≠ 0) : V = ⊤ := by
  have exists_coord : ∃ i, x i ≠ 0 := by
    by_contra! z
    exact nz (by ext i; exact z i)
  obtain ⟨i,hi⟩ := exists_coord
  let s := (-1:Fin d)-i
  let y := perm s x
  have hy := all_perm hd V h s x hx
  have live : y (-1) ≠ 0 := by
    have e : y (s+i) = x i := perm_apply _ _ _
    rw [show s+i = -1 from sub_add_cancel _ _] at e
    exact e.symm ▸ hi
  have f := h (-1) y hy
  rw [turn,if_pos rfl] at f
  have g := all_perm hd V h 1 _ f
  change (perm (1:Fin d) * perm (-1) : Turn d) (flip (-1) y) ∈ V at g
  rw [←perm_add,add_neg_cancel,perm_zero] at g
  have e : y - flip (-1) y ∈ V := V.sub_mem hy g
  rw [isolate] at e
  exact axis_enough V h ((V.smul_mem_iff (mul_ne_zero two_ne_zero live)).mp e)

theorem plane (V : Submodule ℝ (Space 2)) (h : Fixed V)
    (x : Space 2) (hx : x ∈ V) (nz : x ≠ 0) : V = ⊤ := by
  have e : (x 0 ^ 2 + x 1 ^ 2) • axis 0 = x 0 • x - x 1 • quarter x := by
    obtain ⟨q,p⟩ := quarter_apply x
    ext i
    fin_cases i <;> simp [at_axis,q,p] <;> ring
  have pos : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro bad
    have z : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have u : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    exact nz (by ext i; fin_cases i <;> [exact z; exact u])
  have g : (x 0 ^ 2 + x 1 ^ 2) • axis 0 ∈ V := by
    rw [e]
    exact V.sub_mem (V.smul_mem _ hx) (V.smul_mem _ (h 1 x hx))
  exact axis_enough V h ((V.smul_mem_iff pos).mp g)

theorem irreducible (hd : 2 ≤ d) (V : Submodule ℝ (Space d)) (h : Fixed V) :
    V = ⊥ ∨ V = ⊤ := by
  by_cases z : V = ⊥
  · exact Or.inl z
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  right
  rcases eq_or_lt_of_le hd with e | gt
  · subst d
    exact plane V h x hx nz
  exact irreducible_large gt V h x hx nz

end CutOverlaps.History.Junction.Opposite
end

/-! Any word in the rotations, including inverse letters, acts on the finite set of signed coordinate axes. This proves finiteness of the generated subgroup. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

variable {d : ℕ} [NeZero d]

abbrev rotations (d : ℕ) [NeZero d] := Subgroup.closure (range (turn (d := d)))

def Moves (g : Turn d) (s : Fin d) := ∀ i,
  g (axis i) = axis (s+i) ∨ g (axis i) = -axis (s+i)

theorem Moves.turn (s : Fin d) : Moves (turn s) s := by
  intro i
  rw [move_axis]
  split <;> simp

theorem Moves.mul {g h : Turn d} {s t : Fin d} (a : Moves g s) (b : Moves h t) :
    Moves (g*h) (s+t) := by
  intro i
  change g (h (axis i)) = _ ∨ g (h (axis i)) = _
  rw [add_assoc]
  rcases b i with e | e
  · rw [e]
    exact a _
  rw [e,map_neg]
  rcases a (t+i) with u | u
  · exact Or.inr (congrArg Neg.neg u)
  exact Or.inl (by rw [u,neg_neg])

theorem Moves.inv {g : Turn d} {s : Fin d} (a : Moves g s) : Moves g⁻¹ (-s) := by
  intro i
  have k := a (-s+i)
  rw [←add_assoc,add_neg_cancel,zero_add] at k
  rcases k with e | e
  · exact Or.inl (g.symm_apply_eq.mpr e.symm)
  exact Or.inr (g.symm_apply_eq.mpr (by
    change axis i = g (-axis (-s+i))
    rw [map_neg,e,neg_neg]))

theorem signed (g : Turn d) (hg : g ∈ rotations d) : ∃ s, Moves g s := by
  induction hg using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨s,rfl⟩ := h
    exact ⟨s,Moves.turn s⟩
  | one => exact ⟨0,fun i => Or.inl (by rw [zero_add]; rfl)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s+t,hs.mul ht⟩
  | inv x _ hx =>
    obtain ⟨s,hs⟩ := hx
    exact ⟨-s,hs.inv⟩

theorem finite (d : ℕ) [NeZero d] : Finite (rotations d) := by
  let read := fun p : Fin d × Bool => if p.2 then axis p.1 else -axis p.1
  have list (g : rotations d) (i : Fin d) : ∃ p, read p = g.val (axis i) := by
    obtain ⟨s,h⟩ := signed _ g.property
    rcases h i with e | e
    · exact ⟨(s+i,true),e.symm⟩
    exact ⟨(s+i,false),e.symm⟩
  choose code valid using list
  refine Finite.of_injective code ?_
  intro g h e
  apply Subtype.ext
  apply displayed_eq
  intro i
  rw [←valid g i,←valid h i,e]

end CutOverlaps.History.Junction.Opposite
end

/-! There is no need to identify the hidden label by a separate ergodic limit. A score d and actual dimension below two force the common state count to equal the density ceiling d. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

variable {d : ℕ} {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
  [MeasurableSingletonClass A] {p : Law A} {g : SimInput A (Space d)}

theorem exact_count (v : Candidate g p) (main : Complete (Space d)) (fin : p.active.Finite)
    (cap : Ceiling p d) (low : Cost.actual p g.system < 2) : p.active.ncard = d := by
  have h := (v.lower main fin le_rfl).trans_lt low
  rw [finrank_euclideanSpace_fin] at h
  have t : ⌈(d:ℝ)/p.active.ncard⌉₊ < 2 := by exact_mod_cast h
  have k := Nat.ceil_le.mp (show ⌈(d:ℝ)/p.active.ncard⌉₊ ≤ 1 from Nat.le_of_lt_succ t)
  rw [Nat.cast_one,div_le_iff₀ (Nat.cast_pos.mpr (states_positive p fin)),one_mul] at k
  exact le_antisymm cap.count (Nat.cast_le.mp k)

theorem opposite (v : Candidate g p) (main : Complete (Space d)) (hd : 2 ≤ d)
    (fin : p.active.Finite) (cap : Ceiling p d) (low : Cost.actual p g.system < 2) :
    p.active.ncard = d ∧ Separation p.pair (p.pair.fst.prod p.pair.snd) d ∧
      Separation p.μ (joint p.μ 0) d := by
  have k := exact_count v main fin cap low
  exact ⟨k,cuts hd fin k cap.domination⟩

end CutOverlaps.History.Junction.Opposite
end

/-! Use the complete nonzero digit list 1,…,M from the final sentence of the example. This keeps all map labels distinct. The source is the prior independent-state sliding window with a single axis tag. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Frame

abbrev Letter (d B : ℕ) := Mark d 1 B
abbrev Tape (d B : ℕ) := Path (Letter d B)

variable {d B : ℕ} [NeZero d]

def scalar (a : Fin (B+1)) := digit a / ((B:ℝ)+1)

theorem scalar_pos (a : Fin (B+1)) : 0 < scalar a := div_pos (digit_pos a) (by positivity)

theorem scalar_inj : Function.Injective (scalar (B := B)) := by
  intro x y h
  unfold scalar digit at h
  have e := (div_left_inj' (by positivity : (B:ℝ)+1 ≠ 0)).mp h
  exact Fin.ext (by exact_mod_cast add_right_cancel e)

def family (d : ℕ) [NeZero d] (b : 0 < B) : SimInput (Letter d B) (Space d) where
  b x := scalar x.2 • axis x.1.2.1
  U x := turn x.1.1
  r _ := ratio B
  pos _ := ratio_pos b
  small _ := ratio_small B

abbrev maps (d : ℕ) [NeZero d] (b : 0 < B) := (family d b).system

omit [NeZero d] in
theorem axis_unique {i j : Fin d} {x y : Fin (B+1)}
    (e : scalar x • axis i = scalar y • axis j) : i = j ∧ x = y := by
  have c := congrArg (fun v : Space d => v i) e
  by_cases h : i = j
  · subst j
    simp [at_axis] at c
    exact ⟨rfl,scalar_inj c⟩
  simp [at_axis,h] at c
  exact ((scalar_pos x).ne' c).elim

theorem distinct (hd : 2 ≤ d) (b : 0 < B) : Function.Injective (family d b).f := by
  rintro ⟨⟨s,i,j⟩,x⟩ ⟨⟨t,k,l⟩,y⟩ h
  have off := congrArg (fun f : Space d ≃ᵃ[ℝ] Space d => f 0) h
  simp only [SimInput.act,map_zero,smul_zero,add_zero] at off
  obtain ⟨rfl,rfl⟩ := axis_unique (i := i) (j := k) (x := x) (y := y) off
  have lin : turn s = turn t := by
    ext z : 1
    have u := congrArg (fun f : Space d ≃ᵃ[ℝ] Space d => f z) h
    simp only [SimInput.act,family,add_right_inj] at u
    exact smul_right_injective _ (ratio_pos b).ne' u
  rw [turn_inj hd lin,Subsingleton.elim j l]

theorem spans (d : ℕ) [NeZero d] (b : 0 < B) : Cost.Spans (family d b) := by
  let g := family d b
  let x : Tape d B := fun _ => ((0,0,0),0)
  let L := affineSpan ℝ (range g.Y)
  have ne : (L : Set (Space d)).Nonempty := ⟨g.Y x,subset_affineSpan ℝ _ (mem_range_self x)⟩
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ne).mp
  apply spanning
  intro i
  have hit (z : Fin (B+1)) : scalar z • axis i + ratio B • turn 0 (g.Y x) ∈ L :=
    subset_affineSpan ℝ _ (Cost.insert_point g [((0,i,0),z)] x)
  let z : Fin (B+1) := ⟨1,by omega⟩
  have h := AffineSubspace.vsub_mem_direction (hit z) (hit 0)
  rw [vsub_eq_sub,add_sub_add_right_eq_sub,←sub_smul] at h
  have nz : scalar z - scalar (0:Fin (B+1)) ≠ 0 :=
    sub_ne_zero.mpr (scalar_inj.ne (show z ≠ 0 by simp [z,Fin.ext_iff]))
  exact (Submodule.smul_mem_iff _ nz).mp h

theorem rotation_range (d : ℕ) [NeZero d] (b : 0 < B) :
    range (family d b).U = range (turn (d := d)) := by
  ext g
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x.1.1,rfl⟩,
    by rintro ⟨s,rfl⟩; exact ⟨((s,0,0),0),rfl⟩⟩

theorem chi (b : 0 < B) (p : Law (Letter d B)) : Trip.chi p (maps d b).ρ = exponent B := by
  change (∫ _ : Tape d B, exponent B ∂p.μ) = _
  rw [integral_const,probReal_univ,one_smul]

end CutOverlaps.History.Junction.Opposite
end

/-! Pathwise transport along the hidden tape. Only the sign of an axis can fail to telescope. It depends on the finite hidden prefix and never on the independent digits. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

abbrev Background (d : ℕ) := Path (Hint d 1)
variable {d B : ℕ} [NeZero d]

def step (x : Background d) (i : ℕ) := (x i).1 - (x (i+1 : ℤ)).1

def trace (x : Background d) : ℕ → Turn d
  | 0 => 1
  | i+1 => trace x i * turn (step x i)

theorem trace_move (x : Background d) (i : ℕ) : Moves (trace x i) ((x 0).1 - (x i).1) := by
  induction i with
  | zero =>
    intro t
    simp [trace]
  | succ i ih =>
    have h := ih.mul (Moves.turn (step x i))
    rw [step,sub_add_sub_cancel] at h
    simpa only [Nat.cast_succ,trace] using h

def asked (x : Background d) (i : ℕ) := (x i).1 + (x i).2.1
def target (x : Background d) (i : ℕ) := (x 0).1 + (x i).2.1

def sign (x : Background d) (i : ℕ) : Bool :=
  decide (trace x i (axis (asked x i)) = axis (target x i))

theorem signed_trace (x : Background d) (i : ℕ) :
    trace x i (axis (asked x i)) =
      if sign x i then axis (target x i) else -axis (target x i) := by
  have h := trace_move x i (asked x i)
  rw [asked,←add_assoc,sub_add_cancel] at h
  simp only [sign,decide_eq_true_eq]
  split
  · assumption
  exact h.resolve_left (by assumption)

theorem trace_agree {x y : Background d} (n : ℕ) (h : ∀ i : ℕ, i ≤ n → x i = y i) :
    trace x n = trace y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : step x n = step y n := by
      rw [step,step,←Nat.cast_succ,h n (Nat.le_succ n),h (n+1) le_rfl]
    rw [trace,trace,eq,ih (fun i hi => h i (Nat.le_succ_of_le hi))]

theorem sign_agree {x y : Background d} (n : ℕ) (h : ∀ i : ℕ, i ≤ n → x i = y i) :
    sign x n = sign y n := by
  have z : x 0 = y 0 := by simpa using h 0 (Nat.zero_le _)
  rw [Bool.eq_iff_iff]
  simp only [sign,decide_eq_true_eq,trace_agree n h,asked,target,h n le_rfl,z]

theorem sign_m (n : ℕ) : Measurable (fun x : Background d => sign x n) := by
  let read := fun x : Background d => fun i : Fin (n+1) => x i.val
  let extend := fun u : Fin (n+1) → Hint d 1 => fun j : ℤ =>
    if h : j.toNat < n+1 then u ⟨j.toNat,h⟩ else u 0
  have m : Measurable read := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have e : (fun x : Background d => sign x n) = (fun u => sign (extend u) n) ∘ read := by
    funext x
    apply sign_agree
    intro i hi
    simp [extend,read,hi]
  rw [e]
  exact (measurable_of_countable _).comp m

end CutOverlaps.History.Junction.Opposite
end

/-! The exact translation of every finite word in the two-site law, with the signed transported axes for its letters. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Frame
variable {d B : ℕ} [NeZero d]

def hints (x : Tape d B) : Background d := fun i => (x i).1

omit [NeZero d] in
theorem hints_m : Measurable (hints (d := d) (B := B)) :=
  measurable_pi_iff.mpr fun _ => measurable_fst.comp (measurable_pi_apply _)

def term (x : Background d) (i : ℕ) (z : Fin (B+1)) : Space d :=
  scalar z • (if sign x i then axis (target x i) else -axis (target x i))

theorem expansion (b : 0 < B) (x : Tape d B) (n : ℕ) :
    points (family d b).f (chunk n (visible x)) 0 =
      ∑ i : Fin n, ratio B ^ i.val • term (hints x) i.val (x i.val).2 := by
  let T := fun i => (trace (hints x) i)⁻¹
  have h (i : ℕ) (_ : i < n) : (family d b).U (visible x i) = T i * (T (i+1))⁻¹ := by
    simp only [T,trace,inv_inv,inv_mul_cancel_left]
    rfl
  rw [Peel.expand _ (r := ratio B) (fun _ => rfl) _ T h,map_zero,smul_zero,add_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show T 0 = 1 from inv_one,one_mul,show (T i.val)⁻¹ = trace (hints x) i.val
      from inv_inv _]
  change _ • trace (hints x) i.val (scalar (x i.val).2 • axis (asked (hints x) i.val)) = _
  rw [map_smul,signed_trace]
  rfl

theorem grouped (b : 0 < B) (x : Background d) (z : Path (Fin (B+1))) (n : ℕ) :
    points (family d b).f (chunk n (visible (zipper (x,z)))) 0 =
      ∑ i : Fin n, ratio B ^ i.val • term x i.val (z i.val) :=
  expansion b (zipper (x,z)) n

end CutOverlaps.History.Junction.Opposite
end
