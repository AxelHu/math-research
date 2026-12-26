import CutOverlaps.JunctionPartners

/-! Use the total variation error once on each of two unions. In
particular it does not depend on the number of lengths examined. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem substantial (q : Painted p S o F color c C τ) (pt : 0 < τ) (pC : 1 ≤ C)
    (left : w₁ ∈ F) (right : w₂ ∈ F) (same : color w₁ = color w₂)
    (r : Ladder (front S) a)
    (small : C * p.μ.real (miss (front S) (level j-t) b) ≤ τ)
    (m : MeasurableSet G)
    (probe : 12*τ ≤ Bridge.outside p w₁ H)
    (ev : ∀ x ∈ H, ∀ k, front S k x ∈ Icc (level j-t) (level j-t+b) →
      endpoint k w₁ x ∈ G ∨ endpoint k w₂ x ∈ G) :
    w₁ ∈ vertices p S F t b τ G j ∨ w₂ ∈ vertices p S F t b τ G j := by
  let V := fun w : Word A n => witness S (level j-t) b w G
  let M := miss (front S) (level j-t) b
  have incl : H ⊆ M ∪ (V w₁ ∪ V w₂) := by
    intro x hx
    by_cases h : x ∈ M
    · exact Or.inl h
    obtain ⟨k,hk⟩ := not_not.mp h
    exact Or.inr ((ev _ hx _ hk).imp (fun f => ⟨k,hk,f⟩) (fun f => ⟨k,hk,f⟩))
  have a := ((q _ left).2 M (miss_m r _ _)).1
  have b' := mul_le_mul_of_nonneg_left (joint_miss r p (level j-t) b) (zero_le_one.trans pC)
  have e := ((q _ left).2 (V w₂) (witness_m S _ _ _ m)).2 _ right same.symm
  have c := probe.trans ((outside_mono _ _ incl).trans
    ((outside_sub ..).trans (add_le_add_right (outside_sub ..) _)))
  by_cases l : 4*τ ≤ Bridge.outside p w₁ (V w₁)
  · exact Or.inl ⟨left,l⟩
  exact Or.inr ⟨right,by linarith only [c,l,e,a,b',small,pt]⟩

omit [Nonempty A] in
theorem cover_pair (d : IntegrableWords p S) (w : S.stable p W) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (pc : 0 < c) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (low : R * Real.exp (-T) ≤ c) (rot : C₁ * R * Real.exp (-T) ≤ α)
    (f : Outbound p S a)
    (no : NoSwap p S W u B t (c * c₁) ((1+R) * C₁ * Real.exp b) α L G)
    (far : T ≤ level j-t)
    (early : spanCost S (List.ofFn w₁) + (level j-t+b) ≤ u)
    (q : Painted p S o F color c C τ) (pt : 0 < τ) (pC : 1 ≤ C)
    (left : w₁ ∈ F) (right : w₂ ∈ F) (same : color w₁ = color w₂)
    (small : C * p.μ.real (miss (front S) (level j-t) b) ≤ τ)
    (m : MeasurableSet G) (pair : band S p W o c₁ C₁ j w₁ w₂) :
    let H := penalty S L T u B G
    w₁ ∈ vertices p S F t b τ H j ∨ w₂ ∈ vertices p S F t b τ H j := by
  exact substantial q pt pC left right same f.here small (penalty_m f.away _ _ _ _ m)
    (q.probed d po left w₂ W)
    (fun _ hx _ el => bad_partner d w po tr pc p1 p2 low rot f.away no far early pair el hx)

end Flight

end CutOverlaps.History.Junction
end

/-! A single large reverse threshold handles every pair of words in
the finite retained family. The collar threshold is chosen before that family. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem depth_cap (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (o : E) (fin : F.Finite) (p1 : 0 < c₁) (p2 : 0 < C₁) (b : ℝ) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ t : ℝ, 0 ≤ t → ∀ j, ∀ v ∈ F, ∀ w ∈ F,
      band S p W o c₁ C₁ j v w → spanCost S (List.ofFn v) + (level j - t + b) ≤ u := by
  let f := fun z : Word A n × Word A n => spanCost S (List.ofFn z.1) +
    (-Real.log (distance S p W o (List.ofFn z.1) (List.ofFn z.2) / C₁) + b)
  obtain ⟨u,h⟩ := ((fin.prod fin).image f).bddAbove
  refine ⟨max 0 u,le_max_left _ _,fun t pt j v hv w hw e => ?_⟩
  have q := h (mem_image_of_mem f (show (v,w) ∈ F ×ˢ F from ⟨hv,hw⟩))
  have g := (mul_pos p1 (Real.exp_pos _)).trans_le e.2.1
  have l := Real.log_le_log (div_pos g p2)
    ((div_le_iff₀ p2).mpr (e.2.2.trans_eq (mul_comm _ _)))
  rw [Real.log_exp] at l
  refine le_trans ?_ (q.trans (le_max_right _ _))
  unfold f
  dsimp only
  linarith only [pt,l]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pick_collar (p : Law A) (r : Ladder (rear S) a) (L : ℕ)
    (R C₁ : ℝ) (pc : 0 < c) (pa : 0 < α) (pe : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ R * Real.exp (-T) ≤ c ∧ C₁ * R * Real.exp (-T) ≤ α ∧
      p.μ.real {x | T ≤ rear S L x} ≤ ε := by
  have f := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have g := f.const_mul R
  have h := f.const_mul (C₁ * R)
  rw [mul_zero] at g h
  have z := Clock.eventually_full (μ := p.μ) (G := fun T => {x | rear S L x < T})
    (fun T => measurableSet_lt (r.meas L) measurable_const)
    (ae_of_all _ (fun x => eventually_gt_atTop _))
  obtain ⟨T,v,e,d,u⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((g.eventually_lt_const pc).and ((h.eventually_lt_const pa).and
      (z.eventually_lt_const pe)))).exists
  refine ⟨T,v,e.le,d.le,?_⟩
  simpa only [Set.compl_setOf,not_lt] using u.le

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem penalty_small
    (g : p.μ.real G ≤ ε/3)
    (short : p.μ.real {x | T ≤ rear S L x} ≤ ε/3)
    (m : p.μ.real (miss (rear S) u B) ≤ ε/3) :
    p.μ.real (penalty S L T u B G) ≤ ε := by
  refine (measureReal_union_le _ _).trans ?_
  linarith only [measureReal_union_le (μ := p.μ) G {x | T ≤ rear S L x},g,short,m]

end Flight

end CutOverlaps.History.Junction
end

/-! A single small terminal set determines every nontrivial vertex
cover at every sufficiently late level, with the words and colors already fixed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

def CoversBy (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (o : E)
    (c₁ C₁ c C b τ ε : ℝ) : Prop :=
  ∃ J : ℕ, ∀ {n L : ℕ} (F : Set (Word A n)) (color : Word A n → Fin L),
    F.Finite → Painted p S o F color c C τ →
    ∃ t : ℝ, ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real G ≤ ε ∧
    ∀ j : ℕ, J ≤ j → ∀ v ∈ F, ∀ w ∈ F, color v = color w →
      band S p W o c₁ C₁ j v w → v ∈ vertices p S F t b τ G j ∨ w ∈ vertices p S F t b τ G j

theorem late (D : ℝ) : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → D ≤ level j := by
  have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact ⟨⌈D / Real.log 4⌉₊,fun j hj => (div_le_iff₀ h).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj))⟩

theorem vertex_families (d : IntegrableWords p S) (w : S.stable p W)
    (lt : W < (S.carrier p).direction) (strict : S.StrictAt p W) (bridges : S.CommonPieces p)
    (po : o ∈ S.carrier p) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (pc : 0 < c) (pC : 1 ≤ C) (pt : 0 < τ) (pe : 0 < ε)
    (f : Outbound p S a) (r : Inbound p S a) (_pb : 0 ≤ b)
    (small : ∀ t, 0 ≤ t → C * p.μ.real (miss (front S) t b) ≤ τ) :
    CoversBy p S W o c₁ C₁ c C b τ ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨R,hR⟩ := trap d o
  obtain ⟨B,hB,pB⟩ := ((enough r e).and (eventually_ge_atTop (0:ℝ))).exists
  have pR : 0 < R := zero_lt_one.trans_le hR.pos
  obtain ⟨α,H,L,pa,_,choose⟩ := inflexible d w lt strict bridges (mul_pos pc p1)
    (show 0 ≤ (1+R)*C₁*Real.exp b by positivity) e pB
  obtain ⟨T,pT,low,rot,short⟩ := pick_collar p r.here L R C₁ pc pa e
  obtain ⟨J,hJ⟩ := late (T+H)
  refine ⟨J,fun {_ _} F color fin paint => ?_⟩
  obtain ⟨u,pu,cap⟩ := depth_cap S p W o fin p1 p2 b
  obtain ⟨t,ht,G,m,g,no⟩ := choose u pu
  refine ⟨t,penalty S L T u B G,penalty_m r.here _ _ _ _ m,penalty_small g short (hB u pu),?_⟩
  intro j hj v hv y hy same pair
  have far : T ≤ level j - t := by linarith only [ht.2,hJ j hj]
  exact cover_pair d w po hR pc p1 p2 low rot f no far
    (cap t ht.1 j v hv y hy pair) paint pt pC hv hy same (small _ (pT.trans far)) m pair

end Flight

end CutOverlaps.History.Junction
end

/-! The prefix form of the window counting estimate. Its bound is
paid in the original stationary law, before changing to an exterior law. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

def follows (S : Similarities A E) (t b : ℝ) (G : Set (Path A)) :=
  {x | ∃ k, front S k x ∈ Icc t (t+b) ∧ shift k x ∈ G}

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nonempty A] in
theorem follows_m (S : Similarities A E) (t b : ℝ) (m : MeasurableSet G) :
    MeasurableSet (follows S t b G) := by
  unfold follows
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun k =>
    ((front_m S k) measurableSet_Icc).inter (measurable_shift _ m)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem prefix_price (p : Law A) (q : Outbound p S a) (pb : 0 ≤ b)
    (t : ℝ) (mg : MeasurableSet G) :
    p.μ.real (follows S t b G) ≤ (1+b/a) * p.μ.real G := by
  let F := fun i => G ∩ {x | rear S i x ∈ Icc t (t+b)}
  have m (i) : MeasurableSet (F i) := mg.inter (q.away.meas i measurableSet_Icc)
  let s := indices a t b
  have sub : follows S t b G ⊆ ⋃ i ∈ s, shift i ⁻¹' F i := by
    rintro x ⟨i,hi,hx⟩
    exact mem_iUnion₂.mpr ⟨i,contains q.here x hi.2,hx,by rw [mem_setOf,q.undo i x]; exact hi⟩
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s _).trans ?_)
  simp_rw [fun i => (p.moves i).measureReal_preimage (m i).nullMeasurableSet]
  exact fixed (p := p) s (F := F) (fun i _ => m i) q.away pb mg (t := t) (fun _ _ _ h => h)

end Flight

end CutOverlaps.History.Junction
end

/-! A success at a terminal path means that some eligible suffix
has an immediately preceding target in the charged set. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

def previous (n : ℕ) (x : Path A) := block 0 n (shift (-(n:ℤ)) x)

def success (S : Similarities A E) (t b : ℝ) (F : Set (Word A n)) :=
  {x | ∃ k, rear S k x ∈ Icc t (t+b) ∧ previous n (shift (-(k:ℤ)) x) ∈ F}

def price (p : Law A) (F : Set (Word A n)) := p.μ.real {x | block 0 n x ∈ F}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem previous_m (n : ℕ) : Measurable (previous (A := A) n) :=
  (measurable_block 0 n).comp (measurable_shift _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem success_m (S : Similarities A E) (t b : ℝ) (F : Set (Word A n)) :
    MeasurableSet (success S t b F) := by
  unfold success
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun k =>
    ((rear_m S k) measurableSet_Icc).inter
      (measurable_shift _ (previous_m n (to_countable F).measurableSet))

omit [Nonempty A] in
theorem previous_price (p : Law A) (F : Set (Word A n)) :
    p.μ.real (previous n ⁻¹' F) = price p F :=
  (p.moves_back n).measureReal_preimage
    ((measurable_block 0 n) (to_countable F).measurableSet).nullMeasurableSet

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem success_price (q : Outbound p S a) (pb : 0 ≤ b) (t : ℝ) (F : Set (Word A n)) :
    p.μ.real (success S t b F) ≤ (1+b/a) * price p F := by
  rw [←previous_price]
  exact suffix_price (u := t) (H := previous n ⁻¹' F) q.here pb p

end Flight

end CutOverlaps.History.Junction
end

/-! Successful shorter tests read no letters before the beginning
of a later eligible suffix. The raw-cost cutoff makes this exact. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem target_bound (S : Similarities A E) (x : Path A) (n i : ℕ) :
    rear S (n+i) x = rear S i x +
      spanCost S (List.ofFn (previous n (shift (-(i:ℤ)) x))) := by
  rw [previous,Scheme.letters,Nat.add_comm n i,rear_add]
  rfl

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem right_previous (i k : ℕ) (l : n+i ≤ k) (x y : Path A) (v : Word A n) :
    previous n (shift (-(i:ℤ)) (endpoint k v (splice 0 (x,y)))) =
      previous n (shift (-(i:ℤ)) (shift k y)) := by
  funext j
  simp only [previous,block,endpoint,shift]
  rw [plant_future _ _ (by omega)]
  simp only [splice]
  rw [if_neg (by omega)]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem right_rear (S : Similarities A E) (i k : ℕ) (l : i ≤ k) (x y : Path A)
    (v : Word A n) :
    rear S i (endpoint k v (splice 0 (x,y))) = rear S i (shift k y) := by
  unfold rear front
  apply congrArg (spanCost S)
  rw [←Scheme.letters,←Scheme.letters i (shift _ (shift _ y))]
  apply congrArg List.ofFn
  funext j
  simp only [block,endpoint,shift]
  rw [plant_future _ _ (by omega)]
  simp only [splice]
  rw [if_neg (by omega)]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem transfer_success (r : Ladder (rear S) a)
    (limit : ∀ v ∈ F, spanCost S (List.ofFn v) ≤ Q)
    (w : Word A n) (x y : Path A)
    (h : endpoint k w (splice 0 (x,y)) ∈ success S u b F)
    (space : u+b+Q ≤ front S k (splice 0 (x,y))) :
    shift k y ∈ success S u b F := by
  obtain ⟨i,hi,z⟩ := h
  have l : n+i ≤ k := by
    apply (r.order (endpoint k w (splice 0 (x,y)))).le_iff_le.mp
    rw [target_bound,end_cost]
    exact (add_le_add hi.2 (limit _ z)).trans space
  rw [right_previous i k l] at z
  rw [right_rear S i k (by omega)] at hi
  exact ⟨i,hi,z⟩

end Flight

end CutOverlaps.History.Junction
end

/-! Bound the probability of any earlier success under the exterior
law. The additive coloring error is paid once, before summing over lengths. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

def history (S : Similarities A E) (t b : ℝ) (V : ℕ → Set (Word A n)) (I : Finset ℕ) :=
  ⋃ i ∈ I, success S (level i-t) b (V i)

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem history_m (S : Similarities A E) (t b : ℝ) (V : ℕ → Set (Word A n)) (I : Finset ℕ) :
    MeasurableSet (history S t b V I) :=
  MeasurableSet.biUnion I.countable_toSet (fun _ _ => success_m ..)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem history_price (q : Outbound p S a) (pb : 0 ≤ b) (t : ℝ)
    (V : ℕ → Set (Word A n)) (I : Finset ℕ) :
    p.μ.real (history S t b V I) ≤ (1+b/a) * ∑ i ∈ I, price p (V i) := by
  rw [Finset.mul_sum]
  exact (measureReal_biUnion_finset_le I _).trans
    (Finset.sum_le_sum fun _ _ => success_price q pb _ _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem history_joint (q : Outbound p S a) (pb : 0 ≤ b) (t : ℝ)
    (limit : ∀ i ∈ I, ∀ w ∈ V i, spanCost S (List.ofFn w) ≤ Q)
    (gap : ∀ i ∈ I, level i + b + Q ≤ level j) (v : Word A n) :
    (joint p.μ 0).real (witness S (level j-t) b v (history S t b V I)) ≤
      (1+b/a)^2 * ∑ i ∈ I, price p (V i) := by
  have m := history_m S t b V I
  have z : 0 ≤ 1+b/a := by have := q.here.pos; positivity
  rw [sq,mul_assoc]
  refine (joint_bound p (witness_m _ _ _ _ m) ?_).trans
    ((prefix_price p q pb (level j-t) m).trans
      (mul_le_mul_of_nonneg_left (history_price q pb _ _ _) z))
  rintro x y ⟨k,e,h⟩
  obtain ⟨i,hi,l⟩ := mem_iUnion₂.mp h
  refine ⟨k,by rwa [←front_glue S k x y],mem_iUnion₂.mpr ⟨i,hi,?_⟩⟩
  exact transfer_success q.away (limit i hi) v x y l (by linarith only [gap _ hi,e.1])

end Flight

end CutOverlaps.History.Junction
end

/-! Recenter at the end of a charged target, preserving the exterior
law exactly, then pay for the union of all witnessing lengths. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric
open scoped Function

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem recenter {v : Word A n} (hv : v ∈ F) (e : block 0 n x = v)
    (h : Bridge.exterior n x ∈ witness S t b v G) :
    shift n x ∈ follows S t b (G ∩ success S t b F) := by
  subst v
  obtain ⟨k,l,g⟩ := h
  rw [endpoint,replant] at g
  rw [Bridge.exterior,front_glue] at l
  refine ⟨k,l,g,k,?_,?_⟩
  · rwa [rear,back]
  rwa [back,previous,back]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem recenter_charge (q : Outbound p S a) (pb : 0 ≤ b)
    (fin : F.Finite) (mg : MeasurableSet G)
    (large : ∀ v ∈ F, 2*τ ≤ Bridge.outside p v (witness S t b v G)) :
    2*τ * price p F ≤ (1+b/a) * p.μ.real (G ∩ success S t b F) := by
  let U := G ∩ success S t b F
  let Z := follows S t b U
  have mU : MeasurableSet U := mg.inter (success_m ..)
  have mZ : MeasurableSet Z := follows_m _ _ _ mU
  let T := shift n ⁻¹' Z
  let D := fun v : Word A n => {x | block 0 n x = v}
  have sep : Pairwise (Disjoint on D) := by
    intro v w ne
    exact disjoint_left.mpr (fun _ a b => ne (Eq.trans (Eq.symm a) b))
  have full : {x | block 0 n x ∈ F} = ⋃ v ∈ fin.toFinset, D v := by ext; simp [D]
  refine le_trans (b := p.μ.real T) ?_ ?_
  · rw [price,full,measureReal_biUnion_finset (sep.set_pairwise _)
      (fun _ _ => Bridge.letters_m _),Finset.mul_sum]
    have g : Pairwise (Disjoint on fun v => D v ∩ T) :=
      fun _ _ e => (sep e).mono inter_subset_left inter_subset_left
    have u : (⋃ v ∈ fin.toFinset, D v ∩ T) ⊆ T :=
      iUnion₂_subset fun _ _ => inter_subset_right
    refine le_trans ?_ (measureReal_mono (μ := p.μ) u (measure_ne_top _ _))
    rw [measureReal_biUnion_finset (g.set_pairwise _)
      (fun _ _ => (Bridge.letters_m _).inter (measurable_shift _ mZ))]
    refine Finset.sum_le_sum (fun v hv => ?_)
    have a := fin.mem_toFinset.mp hv
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (large _ a) (Bridge.mass_nn p v)).trans ?_
    rw [Bridge.mass_mul_outside]
    exact measureReal_mono (fun x hx => ⟨hx.1,recenter a hx.1 hx.2⟩)
  unfold T
  rw [(p.moves n).measureReal_preimage mZ.nullMeasurableSet]
  exact prefix_price p q pb _ mU

end Flight

end CutOverlaps.History.Junction
end
