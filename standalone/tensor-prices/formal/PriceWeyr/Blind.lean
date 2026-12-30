module

public import PriceWeyr.LinearSystem

/-!
# Upper and lower readout bounds for the actual permutation counts

The lower example is a pair of distinct irreducibles with the same
degree d. For every number of rows at most d the constraint matrix
has total column-degree bound at most d-1. The two specialization
ranks, and therefore the two numbers of solutions, agree.

The upper implication applies to all realizations, not just cyclic
blocks. No general Smith-form sufficiency criterion is needed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Polynomial Binary Blocks

theorem count_formula {H : Type} [Fintype H] [DecidableEq H]
    (p : Label) (b : H) (σ : System H) :
    matchCount (cyclic p.val) σ =
      (2 ^ deg p) ^ (Fintype.card (H ⊕ H) -
        ((constraints b σ).map (AdjoinRoot.mk p.val)).rank) := by
  rw [← specialized_card]
  exact Nat.card_congr ((rowsEquiv b _).subtypeEquiv (constraints_iff b σ)).symm

theorem cyclic_blind (p q : Label) (he : deg p = deg q) {h : ℕ} (hh : h < deg p) :
    SameAll h (cyclic p.val) (cyclic q.val) := by
  classical
  intro H _ hpos hsize σ
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hpos
  have hsum := degree_sum b
  have hp : ∑ j, degrees b j < deg p := by omega
  have hq : ∑ j, degrees b j < deg q := by omega
  rw [count_formula p b, count_formula q b, he,
    rank_same _ _ (constraint_degree b σ) p q hp hq]

universe u
variable {V W : Type u} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]
variable [Finite V] [Finite W] {A : Module.End Bit V} {B : Module.End Bit W} {h : ℕ}

theorem SameAll.necessary (s : SameAll h A B)
    (eq : Module.finrank Bit V = Module.finrank Bit W)
    {z z' : (Label × ℕ) →₀ ℤ} (ha : Presents A z) (hb : Presents B z') :
    agree deg (h / 2) z z' := by
  refine ⟨ha.1.symm.trans ((congrArg Nat.cast eq).trans hb.1), ?_⟩
  intro q j hj
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · simp [cumulative]
  have hcard : Nat.card V = Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := Bit),Module.natCard_eq_pow_finrank (V := W)
      (K := Bit),eq]
  have hd : (q.val ^ j).natDegree = j * deg q := natDegree_pow _ _
  obtain ⟨σ,hσ⟩ := read.{u} (Nat.mul_pos hp (positive q)) _ hd.le (label_eval q j)
  have he := s.paired (j * deg q) (by omega) σ
  rw [hσ V A,hσ W B,hcard,kerSize_eq,kerSize_eq] at he
  have hnull := Nat.pow_right_injective (le_refl 2) (Nat.mul_left_cancel (pow_pos Nat.card_pos 2) he)
  rw [← ha.2 q j hp, ← hb.2 q j hp, hnull]

/-- Compare all pairs of equal-size finite realizations, recording the
two multiplicity arrays and agreement through h+1 rows. The existential
witnesses avoid making a canonical choice of basis or representative. -/
def Observed (h : ℕ) (x y : Family Label) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module Bit E) (_ : Finite E) (T : Module.End Bit E)
    (F : Type) (_ : AddCommGroup F) (_ : Module Bit F) (_ : Finite F) (U : Module.End Bit F),
      Regular T ∧ Regular U ∧ Presents T (heights x) ∧ Presents U (heights y) ∧
        Module.finrank Bit E = Module.finrank Bit F ∧ SameAll h T U

theorem Observed.down {x y : Family Label} {k : ℕ} (hle : h ≤ k) (o : Observed k x y) :
    Observed h x y := by
  obtain ⟨E,gE,mE,fE,T,F,gF,mF,fF,U,rt,ru,pt,pu,he,s⟩ := o
  exact ⟨E,gE,mE,fE,T,F,gF,mF,fF,U,rt,ru,pt,pu,he,
    fun H _ hp hs => s H hp (hs.trans (Nat.succ_le_succ hle))⟩

theorem Observed.necessary {x y : Family Label} (o : Observed h x y) :
    agree deg (h / 2) (heights x) (heights y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pT,pU,eq,s⟩ := o
  exact s.necessary eq pT pU

theorem actual_observations : Observations heights (weights deg) (lengths deg) Observed := by
  refine columns.observations positive Observed (fun o => o.necessary.1) ?_
  intro h x y o
  apply visible_of_counts positive
  intro q j hj
  exact o.necessary.2 q j (by omega)

theorem observed_cyclic (p q : Label) (he : deg p = deg q) (hh : h < deg p) :
    Observed h (Finsupp.single (p,0) 1) (Finsupp.single (q,0) 1) := by
  let _ := p.property.1.finite_adjoinRoot
  let _ := q.property.1.finite_adjoinRoot
  refine ⟨AdjoinRoot p.val, inferInstance, inferInstance, Module.finite_of_finite Bit, cyclic p.val,
    AdjoinRoot q.val, inferInstance, inferInstance, Module.finite_of_finite Bit, cyclic q.val,
    ?_, ?_, ?_, ?_, ?_, cyclic_blind p q he hh⟩
  · exact (congrArg (fun P => Regular (cyclic P)) (pow_one p.val)).mp (cyclic_regular p 1)
  · exact (congrArg (fun P => Regular (cyclic P)) (pow_one q.val)).mp (cyclic_regular q 1)
  · rw [heights_single,one_smul]
    exact (congrArg (fun P => Presents (cyclic P) (column p 0)) (pow_one p.val)).mp
      (cyclic_presents p 0)
  · rw [heights_single,one_smul]
    exact (congrArg (fun P => Presents (cyclic P) (column q 0)) (pow_one q.val)).mp
      (cyclic_presents q 0)
  · rw [cyclic_size p.property.1.ne_zero,cyclic_size q.property.1.ne_zero]
    exact he

theorem actual_blind : BlindPairs heights (weights deg) Observed := by
  intro k
  obtain ⟨p,q,hne,hp,hq⟩ := labels k
  refine ⟨(p,0),(q,0),Finsupp.single (p,0) 1,Finsupp.single (q,0) 1,
    fun e => hne (Prod.mk.inj e).1,hp,hq,?_,?_,?_⟩
  · simp [heights_single,column]
  · simp [heights_single,column]
  · intro h hh
    exact observed_cyclic p q (hp.trans hq.symm) (hh.trans_eq hp.symm)

end PhasePrices.Weyr.Probe
