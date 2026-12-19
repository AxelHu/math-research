import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Data.Set.Countable

/-! A first admissible cylinder is a whole cylinder, not the
intersection of one with a pointwise exceptional or first-hit set.
The selected fibers form a countable disjoint measurable partition
of the union of all admissible fibers. -/
noncomputable section
namespace MultiplicativeConvolutions.FirstGoodCylinders
open Set MeasureTheory Filter
open scoped Classical
variable {X L : Type*} (key : ℕ→X→L) (good : ℕ→L→Prop)
def cell (n : ℕ) (l : L) := {x | key n x=l}
def selected (t : ℕ×L) : Prop := (cell key t.1 t.2).Nonempty ∧ good t.1 t.2 ∧
    ∀ x∈cell key t.1 t.2,∀ j<t.1,¬good j (key j x)
def region := {x : X | ∃ n,good n (key n x)}
def Tag := {t : ℕ×L // selected key good t}
def piece (t : Tag key good) := cell key t.val.1 t.val.2

theorem partition (href : ∀ n k,n≤k→∀ x y,key k x=key k y→key n x=key n y) :
    (⋃ t : Tag key good,piece key good t)=region key good ∧ Pairwise (fun t u=>Disjoint (piece key good t) (piece key good u)) := by
  constructor
  · ext x;constructor
    · intro hx
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
      exact ⟨t.val.1,(show good t.val.1 (key t.val.1 x) by rw [show key t.val.1 x=t.val.2 from ht];exact t.property.2.1)⟩
    · intro hx
      have h₀ : ∃ n,good n (key n x) := hx
      let k := Nat.find h₀
      have hgood : good k (key k x) := Nat.find_spec h₀
      have htag : selected key good (k,key k x) := by
        refine ⟨⟨x,rfl⟩,hgood,?_⟩
        intro y hy j hj
        have he := href j k hj.le y x hy
        rw [he]
        exact Nat.find_min h₀ hj
      exact Set.mem_iUnion.mpr ⟨⟨(k,key k x),htag⟩,rfl⟩
  · intro t u hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ht : key t.val.1 x=t.val.2 := hx
    have hu : key u.val.1 x=u.val.2 := hy
    have ht' : good t.val.1 (key t.val.1 x) := ht.symm ▸ t.property.2.1
    have hu' : good u.val.1 (key u.val.1 x) := hu.symm ▸ u.property.2.1
    obtain h|h|h := lt_trichotomy t.val.1 u.val.1
    · exact u.property.2.2 x hy t.val.1 h ht'
    · exact hne (Subtype.ext (Prod.ext h (ht.symm.trans (by rw [h];exact hu))))
    · exact t.property.2.2 x hx u.val.1 h hu'

theorem measurable_piece [MeasurableSpace X] [MeasurableSpace L] [MeasurableSingletonClass L]
    (hk : ∀ n,Measurable (key n)) (t : Tag key good) : MeasurableSet (piece key good t) :=
  hk _ (measurableSet_singleton _)

instance [Countable L] : Countable (Tag key good) := inferInstanceAs (Countable (Subtype _))

theorem restricted_sum [MeasurableSpace X] [MeasurableSpace L] [MeasurableSingletonClass L] [Countable L]
    (hk : ∀ n,Measurable (key n)) (href : ∀ n k,n≤k→∀ x y,key k x=key k y→key n x=key n y) (Q : Measure X) :
    Q.restrict (region key good)=Measure.sum (fun t : Tag key good=>Q.restrict (piece key good t)) := by
  obtain ⟨hu,hd⟩ := partition key good href
  rw [←hu,Measure.restrict_iUnion hd (measurable_piece key good hk)]
end MultiplicativeConvolutions.FirstGoodCylinders
