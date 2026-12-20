import PenultimateEven.Projection

/-! The order equations force all universal graphs to have triangular
leaves. A connected triple of leaves can be cut out as a single block. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace PenultimateEven

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g : Graph ι} {c x : ι}

def Universal (g : Graph ι) (c : ι) : Prop :=
  ∀ i, i ≠ c → i ∈ g c

def Consistent (P : Graph ι → Prop) : Prop :=
  ∀ {g}, P g → ∀ c, Universal g c → ∃ b, OrderEquation (induced {c} g) b

theorem Four.leaves (R : Four a P) (zero : ∀ i, a i = 0) (hg : P g)
    (U : Universal g c) {i : ι} (hi : i ≠ c) : (g i).card = 3 := by
  have M : Peak a P g c := by
    refine ⟨hg,zero _,?_⟩
    intro y hy j _
    have hj : y j ⊆ univ.erase j := fun k hk =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hk (R.rules.loopless hy _),mem_univ _⟩
    have hc : univ.erase c ⊆ g c := fun k hk => U k (mem_erase.mp hk).1
    have hl := card_le_card hj
    have hr := card_le_card hc
    rw [card_erase_of_mem (mem_univ _),card_univ] at hl hr
    exact hl.trans hr
  exact M.three R (U i hi)

theorem Four.closed (R : Four a P) (hs : 6 ≤ Fintype.card ι)
    (zero : ∀ i, a i = 0) (T : Consistent P) : Closed P := by
  intro g hg c U i j k hi hj hk hjk hji hki
  obtain ⟨b,H⟩ := T hg c U
  have G : Cycles (induced {c} g) := by
    constructor
    · have ho := card_outside ({c} : Finset ι)
      rw [card_singleton] at ho
      omega
    · intro v
      have hn : v.val ≠ c := fun h => v.property (mem_singleton.mpr h)
      have sub : {c} ⊆ g v.val := singleton_subset_iff.mpr (R.rules.symm hg _ _ (U _ hn))
      have ct := card_induced {c} g v
      rw [inter_eq_right.mpr sub,card_singleton,R.leaves zero hg U hn] at ct
      omega
    · intro z hz
      exact R.rules.loopless hg _ (mem_induced.mp hz)
    intro l m he
    exact mem_induced.mpr (R.rules.symm hg _ _ (mem_induced.mp he))
  let u : Outside ({c} : Finset ι) := ⟨i,fun h => hi (mem_singleton.mp h)⟩
  let v : Outside ({c} : Finset ι) := ⟨j,fun h => hj (mem_singleton.mp h)⟩
  let w : Outside ({c} : Finset ι) := ⟨k,fun h => hk (mem_singleton.mp h)⟩
  exact mem_induced.mp (H.triangle G (i := u) (j := v) (k := w)
    (mem_induced.mpr hji) (mem_induced.mpr hki) (fun e => hjk (congrArg Subtype.val e)))

structure Block (g : Graph ι) (c : ι) (A : Finset ι) : Prop where
  size : A.card = 3
  missing : c ∉ A
  rows : ∀ x ∈ A, g x = insert c (A.erase x)

theorem Four.triple (R : Four a P) (zero : ∀ i, a i = 0) (T : Closed P)
    (hg : P g) (U : Universal g c) (hx : x ≠ c) :
    ∃ A, Block g c A ∧ x ∈ A := by
  have hcx := R.rules.symm hg _ _ (U _ hx)
  have ct : ((g x).erase c).card = 2 := by
    rw [card_erase_of_mem hcx,R.leaves zero hg U hx]
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp ct
  have hy' : y ∈ (g x).erase c := by simp [he]
  have hz' : z ∈ (g x).erase c := by simp [he]
  obtain ⟨hy,hyx⟩ := mem_erase.mp hy'
  obtain ⟨hz,hzx⟩ := mem_erase.mp hz'
  have hxy := R.rules.symm hg _ _ hyx
  have hxz := R.rules.symm hg _ _ hzx
  have hzy := T hg c U x y z hx hy hz hyz hyx hzx
  have hyz' := R.rules.symm hg _ _ hzy
  have hyne := ne_of_mem_of_not_mem hyx (R.rules.loopless hg x)
  have hzne := ne_of_mem_of_not_mem hzx (R.rules.loopless hg x)
  let A : Finset ι := {x,y,z}
  have size : A.card = 3 := by simp [A,hyne.symm,hzne.symm,hyz]
  have missing : c ∉ A := by simp [A,hx.symm,hy.symm,hz.symm]
  refine ⟨A,⟨size,missing,?_⟩,by simp [A]⟩
  intro i hi
  have hne := ne_of_mem_of_not_mem hi missing
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · refine insert_subset (R.rules.symm hg _ _ (U _ hne)) ?_
    intro j hj
    obtain ⟨hne',hj⟩ := mem_erase.mp hj
    simp only [A,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact hyx | exact hzx | exact hxy | exact hxz | exact hzy | exact hyz' | contradiction
  rw [card_insert_of_notMem (fun h => missing (mem_of_mem_erase h)),
    card_erase_of_mem hi,size,R.leaves zero hg U hne]

theorem Four.two_blocks (R : Four a P) (zero : ∀ i, a i = 0) (T : Closed P)
    (hg : P g) (U : Universal g c) (hs : 6 ≤ Fintype.card ι) :
    ∃ A B, Block g c A ∧ Block g c B ∧ Disjoint A B := by
  have news (F : Finset ι) (hf : F.card < 6) : ∃ x, x ∉ F := by
    by_contra! hall
    have sub : univ ⊆ F := fun i _ => hall i
    have := card_le_card sub
    rw [card_univ] at this
    omega
  obtain ⟨x,hx⟩ := news {c} (by simp)
  obtain ⟨A,HA,_⟩ := R.triple zero T hg U (fun e => hx (mem_singleton.mpr e))
  obtain ⟨y,hy⟩ := news (insert c A) (by rw [card_insert_of_notMem HA.missing,HA.size]; decide)
  have hyc : y ≠ c := fun e => hy (mem_insert.mpr (Or.inl e))
  have hya : y ∉ A := fun h => hy (mem_insert_of_mem h)
  obtain ⟨B,HB,hb⟩ := R.triple zero T hg U hyc
  refine ⟨A,B,HA,HB,disjoint_left.mpr ?_⟩
  intro i hi hi'
  have hyi := (ne_of_mem_of_not_mem hi hya).symm
  have hedge : y ∈ g i := by
    rw [HB.rows i hi']
    exact mem_insert_of_mem (mem_erase.mpr ⟨hyi,hb⟩)
  rw [HA.rows i hi] at hedge
  exact hya (mem_of_mem_erase ((mem_insert.mp hedge).resolve_left hyc))

end PenultimateEven
