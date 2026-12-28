module
public import CommutingLifts.CumulantsCounts

/-!
# Evaluation of the actual leading polynomial with compatible signs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

open Equiv Finset MvPolynomial
open scoped Classical

namespace Stock

variable {V L K : Type*} [LinearOrder L] [CommRing K] [Fintype V]

def active (E : V → V → Prop) (w : V → L) (e : V × V) :=
  E e.1 e.2 ∧ w e.2 < w e.1

def pivot (r : V × V → MvPolynomial V K) (E : V → V → Prop) (w : V → L) :=
  ∏ e : V × V, if active E w e then r e else 1

theorem extra (r : V × V → MvPolynomial V K) (E : V → V → Prop) (w : V → L)
    {u v : V} (h : w u ≤ w v) :
    pivot r (fun a b => E a b ∨ a = u ∧ b = v) w = pivot r E w := by
  apply Finset.prod_congr rfl
  rintro ⟨a,b⟩ _
  simp only [active]
  split_ifs <;> grind

theorem remove (r : V × V → MvPolynomial V K) (E : V → V → Prop) (w : V → L)
    {u v : V} (he : E u v) (h : w v < w u) :
    r (u,v) * pivot r (fun a b => E a b ∧ ¬(a = u ∧ b = v)) w = pivot r E w := by
  have hr : r (u,v) = ∏ e : V × V, if e = (u,v) then r e else 1 := by simp
  rw [hr, pivot, pivot, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro ⟨a,b⟩ _
  by_cases hab : a = u ∧ b = v
  · obtain ⟨rfl,rfl⟩ := hab
    simp [active,he,h]
  · simp [active,hab]
    split_ifs <;> grind

end Stock
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

/-- Orient each root by the column order. This fixes the independent
sign of a generator, even when the attack itself wraps to the next content. -/
def root (K : Type*) [CommRing K] (e : V × V) : MvPolynomial V K :=
  if g.col e.2 < g.col e.1 then X e.2 - X e.1 else X e.1 - X e.2

omit [Fintype V] [Fintype C] in
theorem root_dvd (u v : V) :
    (X u - X v : MvPolynomial V K) ∣ g.root K (u,v) := by
  unfold root
  split
  · rw [← neg_sub, neg_dvd]
  · exact dvd_rfl

omit [Fintype V] [Fintype C] in
theorem root_value {p : Pairs C} {u v : V} (h : g.Step p u v) :
    g.column K (g.root K (u,v)) = factor K p := by
  rcases g.options h with ⟨a,b,_⟩|⟨a,b,_⟩ <;>
    simp [root,a,b,not_lt.mpr p.property.le,p.property,factor]

omit [Fintype V] [Fintype C] in
theorem pair_unique {u v : V} (h : g.Attack u v) : ∃! p : Pairs C, g.Step p u v := by
  rcases h with ⟨hc,he⟩|⟨hc,he⟩
  · refine ⟨⟨(g.col u,g.col v),hc⟩,⟨.inl ⟨hc,he⟩,.inl rfl,.inr rfl⟩,?_⟩
    intro q hq
    rcases g.options hq with ⟨a,b,_⟩|⟨a,b,_⟩
    · exact Subtype.ext (Prod.ext a.symm b.symm)
    · rw [a,b] at hc
      exact (lt_asymm hc q.property).elim
  · refine ⟨⟨(g.col v,g.col u),hc⟩,⟨.inr ⟨hc,he⟩,.inr rfl,.inl rfl⟩,?_⟩
    intro q hq
    rcases g.options hq with ⟨a,b,_⟩|⟨a,b,_⟩
    · rw [a,b] at hc
      exact (lt_asymm hc q.property).elim
    · exact Subtype.ext (Prod.ext b.symm a.symm)

variable [LinearOrder L]
omit [Fintype V] in
theorem by_pair (B : Setoid T) (w : V → L) (e : V × V) :
    g.column K (if Stock.active (g.graph B) w e then g.root K e else 1) =
      ∏ p : Pairs C,
        if g.Step p e.1 e.2 ∧ w e.2 < w e.1 ∧ g.together B p then factor K p else 1 := by
  by_cases he : g.Attack e.1 e.2
  · obtain ⟨p,hp,hu⟩ := g.pair_unique he
    rw [Finset.prod_eq_single_of_mem p (Finset.mem_univ _)]
    · simp only [Stock.active, g.keep B hp, hp, true_and]
      by_cases h : g.together B p <;> by_cases h' : w e.2 < w e.1 <;>
        simp [h,h',g.root_value hp]
    · intro q _ hn
      have : ¬g.Step q e.1 e.2 := mt (hu q) hn
      simp [this]
  · simp [Stock.active,graph,Step,he]

theorem good_value (B : Setoid T) {w : V → L} (hw : g.Valid w) :
    g.column K (Stock.pivot (g.root K) (g.graph B) w) =
      g.denominator K * g.external K B (g.score w) := by
  rw [Stock.pivot,map_prod,denominator,external,← Finset.prod_mul_distrib]
  simp only [g.by_pair B w]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : g.together B p
  · simp only [h, and_true, true_and, ← Finset.prod_filter, Finset.prod_const]
    have hcnt : g.score w p =
        #{e : V × V | g.Step p e.1 e.2 ∧ w e.2 < w e.1} := Fintype.card_subtype _
    rw [← hcnt]
    by_cases hi : g.inner p
    · simp [hi,g.exact_internal hw hi]
    · simp [hi]
  · have hn := mt (g.retain B (p := p)) h
    simp [h,hn]

end Grid

end Cumulants

end
end CommutingLifts
