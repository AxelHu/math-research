import CutOverlaps.ChainClassification

/-! Actual words of an arbitrary common length, including the case when the distinct products are already separated. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

open MeasureTheory ProbabilityTheory History.Cylinder

theorem letters (G : Generators A) (w : MobiusOverlaps.Cuts.Path A) (m : ℕ) :
    ∃ a : Scale.Support G.family.system m, ∀ x : unitInterval,
      composeMaps G.map m w x = (a.val • x : unitInterval) := by
  induction m with
  | zero => exact ⟨(Piece.empty G).value,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    have mem : a.val * G.letter (w m) ∈ G.family.system.maps (m+1) :=
      History.Markers.extend _ a.property (G.mem_letters.mpr ⟨_,rfl⟩)
    refine ⟨⟨_,mem⟩,fun x => ?_⟩
    rw [composeMaps,Function.comp_apply]
    exact ha (G.restrict _ x)

theorem words (G : Generators A) (pos : 0 < ℓ) :
    ∃ (S : SlotLaw G) (e : Word A ℓ ≃ S.A), Spells S e := by
  let n := Fintype.card (Word A ℓ)
  letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : Word A ℓ ≃ Fin n := Fintype.equivFin _
  choose f hf using fun u => letters G (extend (e.symm u)) ℓ
  let S : SlotLaw G := { A := Fin n, ν := coin n, length := ℓ, positive := pos, spell := f }
  exact ⟨S,e,rfl,fun u x => (hf u x).symm⟩

end CutOverlaps.Rows
end

/-! Split each independent word at the L-th slot. All the other fillings enter the public template with their original product mass. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

variable {U : Type} [Fintype U] {q : U → ℝ}

abbrev Inputs (U : Type) (N : Fin d → ℕ) := ∀ i, Word U (N i)

def weights (q : U → ℝ) (N : Fin d → ℕ) (w : Inputs U N) : ℝ :=
  ∏ i, law q (w i)

def counts (L : ℕ) (N : Fin d → ℕ) (i : Fin d) := L + N i

theorem weights_full (h : Full q) (N : Fin d → ℕ) : Full (weights q N) := by
  refine ⟨fun w => Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => h.positive _)),?_⟩
  unfold weights
  rw [← Fintype.prod_sum (κ:=fun i => Word U (N i)) (fun i x => law q x)]
  apply Finset.prod_eq_one
  intro i _
  exact (reindexed (Equiv.refl (Word U (N i))) h).mass

def assemble (N : Fin d → ℕ) (L : ℕ) :
    Inputs U N × Row (Word U L) d ≃ Inputs U (counts L N) where
  toFun w i := Fin.append (w.2 i) (w.1 i)
  invFun w := (fun i => ((Fin.appendEquiv L (N i)).symm (w i)).2,
    fun i => ((Fin.appendEquiv L (N i)).symm (w i)).1)
  left_inv w := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.snd ((Fin.appendEquiv L (N i)).symm_apply_apply (w.2 i,w.1 i))
    funext i
    exact congrArg Prod.fst ((Fin.appendEquiv L (N i)).symm_apply_apply (w.2 i,w.1 i))
  right_inv w := by
    funext i
    exact (Fin.appendEquiv L (N i)).apply_symm_apply (w i)

theorem split (q : z.S.A → ℝ) (N : Fin d → ℕ) (v : Inputs z.S.A N) (w : Fill z d L) :
    weights q (counts L N) (assemble N L (v,w)) = weights q N v * filling (z:=z) q w := by
  have eq : filling (z:=z) q w = ∏ i, law q (w i) := by
    unfold filling law
    rw [← Equiv.prod_comp (toLex : Fin d × Fin L ≃ Fin d ×ₗ Fin L),Fintype.prod_prod_type]
    rfl
  rw [eq,weights,weights,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change (∏ j, q (Fin.append (w i) (v i) j)) = _
  rw [Fin.prod_univ_add,mul_comm]
  simp only [Fin.append_left,Fin.append_right,law]

variable [Fintype T] {ρ : T → ℝ}

abbrev Expanded (U : Type) (N : T → Fin d → ℕ) := Σ b, Inputs U (N b)

def expand (q : U → ℝ) (N : T → Fin d → ℕ) (ρ : T → ℝ) (x : Expanded U N) :=
  ρ x.1 * weights q (N x.1) x.2

theorem expand_law (h : Full q) (N : T → Fin d → ℕ) (p : Law ρ) :
    Law (expand q N ρ) := by
  refine ⟨fun x => mul_nonneg (p.nn x.1) ((weights_full h _).positive x.2).le,?_⟩
  rw [Fintype.sum_sigma]
  simp only [expand,← Finset.mul_sum,(weights_full h _).mass,mul_one,p.mass]

end CutOverlaps.Rows
end

/-! Condition on the excess slots in each guard. The retained L positions still form an ordered disjoint placement, even when the original counts differ from one guard to another. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

def retain {U : Type} (s : Word U n) (x : Word U L) (i : Fin n) : U :=
  if hi : i.val < L then x ⟨i.val,hi⟩ else s i

variable {S : SlotLaw G}

theorem retained {f : Word S.A n → Piece G} (ok : S.Placed f)
    (seed : Word S.A n) (small : L ≤ n) :
    S.Placed (fun x : Word S.A L => f (retain seed x)) := by
  induction ok generalizing L with
  | closed p =>
    have eq : L = 0 := by omega
    subst L
    exact SlotLaw.Placed.closed p
  | free =>
    rcases (show L = 0 ∨ L = 1 from by omega) with rfl|rfl
    · exact SlotLaw.Placed.closed (S.letter (seed 0))
    exact SlotLaw.Placed.free
  | @join k l m f g count left _ ih₁ ih₂ =>
    subst m
    let a (i : Fin k) := seed (Fin.castAdd l i)
    let b (i : Fin l) := seed (Fin.natAdd k i)
    by_cases few : L ≤ k
    · have right (x : Word S.A L) :
          (fun i : Fin l => retain seed x (Fin.natAdd k i)) = b := by
        funext i
        have no : ¬ (Fin.natAdd k i).val < L := by
          change ¬ k+i.val < L
          omega
        exact dif_neg no
      change S.Placed (fun x : Word S.A L =>
        (f (retain a x)).join (g (fun i => retain seed x (Fin.natAdd k i))))
      simp only [right]
      exact (ih₁ a few).after (g b)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge few)
    have first (x : Word S.A (k+j)) :
        (fun i : Fin k => retain seed x (Fin.castAdd l i)) =
          fun i : Fin k => x (Fin.castAdd j i) := by
      funext i
      have yes : (Fin.castAdd l i).val < k+j := by
        change i.val < k+j
        omega
      exact dif_pos yes
    have second (x : Word S.A (k+j)) :
        (fun i : Fin l => retain seed x (Fin.natAdd k i)) =
          retain b (fun t : Fin j => x (Fin.natAdd k t)) := by
      funext i
      have test : (Fin.natAdd k i).val < k+j ↔ i.val < j := Nat.add_lt_add_iff_left
      by_cases hi : i.val < j
      · rw [retain,dif_pos (test.mpr hi),retain,dif_pos hi]
        rfl
      rw [retain,dif_neg (mt test.mp hi),retain,dif_neg hi]
    change S.Placed (fun x : Word S.A (k+j) =>
      (f (fun i => retain seed x (Fin.castAdd l i))).join
        (g (fun i => retain seed x (Fin.natAdd k i))))
    simp only [first,second]
    exact SlotLaw.Placed.join rfl left (ih₂ b (by omega))

theorem freeze_tail {f : Word S.A (L+n) → Piece G} (ok : S.Placed f) (s : Word S.A n) :
    S.Placed (fun x : Word S.A L => f (Fin.append x s)) := by
  let seed := Fin.append (Classical.arbitrary (Word S.A L)) s
  have eq (x : Word S.A L) : retain seed x = Fin.append x s := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left,retain,dif_pos (show (Fin.castAdd n j).val < L from j.isLt)]
      rfl
    rw [Fin.append_right,retain,dif_neg (show ¬ (Fin.natAdd L j).val < L by change ¬ L+j.val < L; omega)]
    exact Fin.append_right _ _ _
  simpa only [eq] using retained ok seed (Nat.le_add_right L n)

end CutOverlaps.Rows
end

/-! Varying slot counts. In guard i the template specifies N i additional free positions, with the same independent law at every position. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

structure Layout (S : SlotLaw G) (L : ℕ) (N : Fin d → ℕ) where
  outer : Fin d → Piece G
  guard : ∀ i, Word S.A (L + N i) → Piece G
  free : ∀ i, S.Placed (guard i)

namespace Layout
variable {S : SlotLaw G}
variable {N : Fin d → ℕ} (h : Layout S L N)

def product (p : Fin d → Piece G) (w : Inputs S.A (counts L N)) : Piece G :=
  pack (List.ofFn fun i => (h.outer i).join ((p i).join (h.guard i (w i))))

def fix (v : Inputs S.A N) : Pattern S d L where
  outer := h.outer
  guard := fun i x => h.guard i (Fin.append x (v i))
  free i := freeze_tail (h.free i) (v i)

theorem product_eq (p : Fin d → Piece G) (v : Inputs S.A N) (w : Row (Word S.A L) d) :
    (h.fix v).product p w = h.product p (assemble N L (v,w)) := rfl

end Layout

variable [Fintype T] [Fintype X] {N : T → Fin d → ℕ}

abbrev Report (S : SlotLaw G) (X Y : Type*) (N : T → Fin d → ℕ) (L : ℕ) :=
  ∀ b, Inputs S.A (counts L (N b)) → X → Y

def readout (R : Report z.S X Y N L) (g : Expanded z.S.A N × Fill z d L) :=
  R g.1.1 (assemble (N g.1.1) L (g.1.2,g.2))

def charge {S : SlotLaw G} (p : X → ℝ) (q : S.A → ℝ) (ρ : T → ℝ)
    (D : Targets G n M d X) (t : ℝ) (R : Report S X Y N L) :=
  ∑ b, ρ b * reported p (weights q (counts L (N b))) (D.label t) (R b)

theorem charge_eq (p : X → ℝ) (q : z.S.A → ℝ) (ρ : T → ℝ)
    (D : Targets G n M d X) (t : ℝ) (R : Report z.S X Y N L) :
    reported p (joint (z:=z) q (expand q N ρ)) (D.label t) (readout R) =
      charge (S:=z.S) p q ρ D t R := by
  rw [reported,Fintype.sum_prod_type,Fintype.sum_sigma,charge]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [reported,← Equiv.sum_comp (assemble (N b) L),Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [split (z:=z)]
  simp only [joint,expand,readout,mul_assoc]

end CutOverlaps.Rows
end

/-! Apply the calibrated fixed-slot estimate after conditioning on exactly the excess positions. No separate count cap or probability floor is imposed. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

variable [Fintype X] [Fintype T] {N : T → Fin d → ℕ}
    (D : Targets G n M d X)

variable {S : SlotLaw G} (H : ∀ b, Layout S L (N b)) (R : Report S X Y N L)

structure Admits (C m : ℕ) (t u : ℝ) : Prop where
  size : ∀ b x w, ((H b).product (D.a x) w).length ≤ m
  close : ∀ b w x y, D.label t y = D.label t x → R b w y = R b w x →
    ∀ s : unitInterval, dist (((H b).product (D.a x) w).act s)
      (((H b).product (D.a y) w).act s) ≤ requested C m n u

theorem variable_slots (B : ∀ b, Layout z.S L (N b)) (Z : Report z.S X Y N L)
    {q : z.S.A → ℝ} (hq : Full q) (hm : 0 < M) (a : Mix q)
    (p : X → ℝ) (ρ : T → ℝ) (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1) (hr : Law ρ)
    (early : (constant z M:ℝ)*m ≤ t) (late : t ≤ u) (ok : Admits D B Z (constant z M) m t u) :
    conditional p (D.label t) (D.label u) ≤ charge (S:=z.S) p q ρ D t Z +
      d * (Real.log (1 + ((M:ℝ)^n - 1) * bill (a.rate z.c) L) / Real.log 2) := by
  rw [← charge_eq]
  apply entropy a hq hm D (fun g : Expanded z.S.A N => (B g.1).fix g.2) (readout Z)
    hp ht (expand_law hq N hr) early late
  intro g
  exact ⟨fun x w => ok.size g.1 x (assemble _ _ (g.2,w)),
    fun w x y => ok.close g.1 (assemble _ _ (g.2,w)) x y⟩

end CutOverlaps.Rows
end

/-! Under exponential separation, the coarse labels alone determine all the target maps. This branch needs neither a close pair nor a lower bound on the number of free slots. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

variable [Fintype X] [Fintype T] {N : T → Fin d → ℕ}
    {S : SlotLaw G} {D : Targets G n M d X} {H : ∀ b, Layout S L (N b)}
    {R : Report S X Y N L} {C : ℕ}

omit [Fintype T] in
theorem Admits.target_size (ok : Admits D H R C m t u) (b : T) (x : X) (i : Fin d) :
    (D.a x i).length ≤ m := by
  let w := Classical.arbitrary (Inputs S.A (counts L (N b)))
  have le := ok.size b x w
  unfold Layout.product at le
  rw [pack_at _ (i.val+1),start_next _ i,joined_length,joined_length] at le
  simp only [joined_length] at le
  omega

omit [Fintype T] in
theorem Strong.zero (h : Strong G C) (hm : 0 < M)
    (early : (C:ℝ)*m ≤ t) (ok : Admits D H R C m t u) (b : T) (p : X → ℝ) :
    conditional p (D.label t) (D.label u) = 0 := by
  have refined (x y : X) (same : D.label t y = D.label t x) : D.label u y = D.label u x := by
    funext i
    have he : (C:ℝ) * (D.a x i).length ≤ t :=
      le_trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (ok.target_size b x i)) (Nat.cast_nonneg _)) early
    have exact_map := h.equal _ _ (D.positive x i) (D.same x y i)
      (fun w => (D.near hm same i w).trans
        (tolerance_anti (by rw [Nat.cast_mul]; exact he)))
    have exact_value : D.value i y = D.value i x := Subtype.ext (congrArg mapAt exact_map.symm)
    rw [Targets.label,Targets.label,exact_value]
  unfold conditional
  exact sub_eq_zero.mpr (entropy_same p (fun x y =>
    ⟨fun he => congrArg Prod.fst he,fun he => Prod.ext he (refined x y he)⟩))

theorem separated (h : Strong G C) (hm : 0 < M) (q : S.A → ℝ)
    (hq : Full q) (p : X → ℝ) (ρ : T → ℝ) (hp : ∀ x, 0 < p x) (hr : Law ρ)
    (early : (C:ℝ)*m ≤ t) (ok : Admits D H R C m t u) (c : ℝ) :
    conditional p (D.label t) (D.label u) ≤ charge (S:=S) p q ρ D t R +
      d * (Real.log (1 + ((M:ℝ)^n - 1) * bill c L) / Real.log 2) := by
  obtain ⟨b⟩ : Nonempty T := by
    by_contra! no
    simpa using hr.mass
  rw [h.zero hm early ok b p]
  refine add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) ?_)
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hr.nn i) (reported_nonneg hp
        (fun w => ((weights_full hq _).positive w).le) _ _)
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply Real.log_nonneg
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast hm))) (by unfold bill; positivity))

end CutOverlaps.Rows
end

/-! Collision entropy estimate for the original nonprojective interval family. The alphabet keeps all spellings, and no separation or crowding hypothesis is required. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

def Estimate (S : SlotLaw G) (M : ℕ) (q : S.A → ℝ) (C : ℕ) (c : ℝ) :=
  ∀ (X Y T : Type*) [Fintype X] [Fintype T] (n m d L : ℕ) (t u : ℝ),
    (C:ℝ)*m ≤ t → t ≤ u →
    ∀ (D : Targets G n M d X) (N : T → Fin d → ℕ) (H : ∀ b, Layout S L (N b))
      (R : Report S X Y N L) (p : X → ℝ) (ρ : T → ℝ),
    (∀ x, 0 < p x) → ∑ x, p x = 1 → Law ρ → Admits D H R C m t u →
    conditional p (D.label t) (D.label u) ≤ charge (S:=S) p q ρ D t R +
      d * (Real.log (1 + ((M:ℝ)^n - 1) * bill c L) / Real.log 2)

theorem many (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ j, G.map j x = x)
    (np : ¬ History.Markers.Projective G.map) (hm : 0 < M) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ (S : SlotLaw G) (e : Word A ℓ ≃ S.A), Spells S e ∧
      ∀ q : S.A → ℝ, Full q → ∃ C : ℕ, 0 < C ∧ ∃ c > 0, Estimate S M q C c := by
  by_cases sep : ∃ E, History.Cylinder.Separated G E
  · obtain ⟨E,hE⟩ := sep
    obtain ⟨C,pos,hC⟩ := strong hE
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    obtain ⟨S,e,letters⟩ := words G hℓ
    refine ⟨S,e,letters,?_⟩
    intro q hq
    refine ⟨C,pos,1,zero_lt_one,?_⟩
    intro X Y T _ _ n m d L t u early _ D N H R p ρ hp _ hr ok
    exact separated hC hm q hq p ρ hp hr early ok 1
  obtain ⟨r⟩ := atlas an moves np sep
  filter_upwards [spellings r] with ℓ hℓ
  obtain ⟨z,e,letters⟩ := hℓ
  refine ⟨z.S,e,letters,?_⟩
  intro q hq
  obtain ⟨a⟩ := hq.mix
  refine ⟨_,constant_pos z M,_,a.rate_pos z.pay,?_⟩
  intro X Y T _ _ n m d L t u early late D N H R p ρ hp total hr ok
  exact variable_slots D H R hq hm a p ρ hp total hr early late ok

end CutOverlaps.Rows
end
