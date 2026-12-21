import ConicDetection.OrbitCases

/-!
# From arbitrary eight-site permutations to the verified motions

The normalization and regrouping use the original balanced fibres.
The last step recovers the site order rather than assuming the
matching rows have already been put in a prescribed order.
-/

namespace ConicDetection

variable {I J : Type*}

/-- Relabel both row sets, independently. -/
def relabel (π : J → Equiv.Perm I) (a b : Equiv.Perm I) (j : J) : Equiv.Perm I :=
  (a.trans (π j)).trans b

namespace Four

/-- A statement about finite permutations only. 'σ' orders the eight
sites and 'a,b' rename the rows of the two tables. -/
def OrbitCount : Prop :=
  ∀ π : Fin 8 → Equiv.Perm (Fin 4), Function.Injective π →
    (∀ i j, (Finset.univ.filter fun t => π t i = j).card = 2) →
    ∃ (l : Layout) (σ : Equiv.Perm (Fin 8)) (a b : Equiv.Perm (Fin 4)),
      wire l = relabel (π ∘ σ) a b ∨
      wire l = relabel (fun t => (π (σ t)).symm) a b

namespace Orbit

open Finset

abbrev Wiring := Fin 8 → Equiv.Perm Symbol

def Balanced (p : Wiring) : Prop :=
  ∀ i j, (univ.filter fun t => p t i = j).card = 2

private theorem encode (p : Equiv.Perm Symbol) (j : Symbol) (hj : p 0 = j) :
    ∃ k, entry j k = ⇑p := by
  subst j
  obtain ⟨k,h0,h1,h2,h3⟩ := find_entry (p 0) (p 1) (p 2) (p 3)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
  refine ⟨k, ?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem fibre {p : Wiring} (hi : Function.Injective p) (hb : Balanced p)
    (j : Symbol) :
    ∃ k, (∑ t ∈ univ with p t 0 = j, weight (p t)) = costs j k ∧
      (∀ r, ∃ t, select j k r = ⇑(p t)) ∧
      (∀ t, p t 0 = j → select j k false = ⇑(p t) ∨ select j k true = ⇑(p t)) := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (hb 0 j)
  have hx' : x ∈ univ.filter (fun t => p t 0 = j) := by rw [he]; simp
  have hy' : y ∈ univ.filter (fun t => p t 0 = j) := by rw [he]; simp
  obtain ⟨i,hx⟩ := encode (p x) j (mem_filter.mp hx').2
  obtain ⟨l,hy⟩ := encode (p y) j (mem_filter.mp hy').2
  have hil : i ≠ l := by
    intro h
    subst l
    exact hxy (hi (Equiv.Perm.ext (congrFun (hx.symm.trans hy))))
  obtain ⟨k,hk⟩ := find_duo i l hil
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [he, sum_pair hxy]
    rcases hk with hk|hk <;> simp [costs, hk, hx, hy, add_comm]
  · intro r
    rcases hk with hk|hk <;> cases r <;> simp only [select, hk] <;>
      first | exact ⟨x,hx⟩ | exact ⟨y,hy⟩
  · intro t ht
    have hm : t ∈ univ.filter (fun q => p q 0 = j) := mem_filter.mpr ⟨mem_univ _,ht⟩
    rw [he, mem_insert, mem_singleton] at hm
    rcases hm with rfl|rfl <;> rcases hk with hk|hk <;> simp [select, hk, hx, hy]

private theorem total {p : Wiring} (hb : Balanced p) :
    ∑ t, weight (p t) = target := by
  have part (i : Symbol) (f : Symbol → ℕ) :
      ∑ t, f (p t i) = ∑ j, 2 * f j := by
    rw [← sum_fiberwise univ (fun t => p t i)]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = ∑ _t ∈ univ.filter (fun t => p t i = j), f j :=
        sum_congr rfl (fun _ h => congrArg f (mem_filter.mp h).2)
      _ = _ := by rw [sum_const, hb, smul_eq_mul]
  simp only [weight, sum_add_distrib]
  rw [part 1 (fun j => 16 ^ j.val), part 2 (fun j => 16 ^ (4 + j.val)),
    part 3 (fun j => 16 ^ (8 + j.val))]
  simp only [Fin.sum_univ_four]
  decide +kernel

/-- Each row of the chosen table comes from the original wiring. -/
theorem normalized {p : Wiring} (hi : Function.Injective p) (hb : Balanced p)
    (h0 : ∀ i, p 0 i = i) :
    ∃ m : Motion, ∀ s : Fin 8, ∃ t : Fin 8, ∀ i : Symbol, matchesRow m s (p t) i := by
  obtain ⟨a,ha,ua,va⟩ := fibre hi hb 0
  obtain ⟨b,hb',ub,_⟩ := fibre hi hb 1
  obtain ⟨c,hc,uc,_⟩ := fibre hi hb 2
  obtain ⟨d,hd,ud,_⟩ := fibre hi hb 3
  have hfirst : a.val < 5 := by
    apply first_pair
    rcases va 0 (h0 0) with h|h
    · exact Or.inl fun i => (congrFun h i).trans (h0 i)
    · exact Or.inr fun i => (congrFun h i).trans (h0 i)
  have hcst := total hb
  rw [← sum_fiberwise univ (fun t => p t 0), Fin.sum_univ_four, ha, hb', hc, hd] at hcst
  have hm := all_cases a hfirst b c d hcst
  refine ⟨move a b c d, fun s => ?_⟩
  obtain ⟨t,ht⟩ := hm s
  have he : ∃ u, rows a b c d t = ⇑(p u) := by
    fin_cases t
    · exact ua false
    · exact ua true
    · exact ub false
    · exact ub true
    · exact uc false
    · exact uc true
    · exact ud false
    · exact ud true
  obtain ⟨u,hu⟩ := he
  rw [hu] at ht
  exact ⟨u,ht⟩

private theorem frame {l : Layout} {s : Fin 8} {A B P : Equiv.Perm Symbol}
    (h : ∀ i, P (A (forward l s i)) = B i) :
    wire l s = (A.trans P).trans B.symm := by
  apply Equiv.Perm.ext
  intro j
  obtain ⟨i,rfl⟩ := (wire l s).symm.surjective j
  rw [Equiv.apply_symm_apply]
  change i = B.symm (P (A (forward l s i)))
  rw [h, Equiv.symm_apply_apply]

private theorem order {l : Layout} (f : Fin 8 → Fin 8) (p : Wiring)
    (h : ∀ s, wire l s = p (f s)) :
    ∃ σ : Equiv.Perm (Fin 8), ∀ s, wire l s = p (σ s) := by
  have hi : Function.Injective f := by
    intro s t he
    apply forward_injective l
    have hw : wire l s = wire l t := by rw [h, h, he]
    exact congrArg (fun e : Equiv.Perm Symbol => ⇑e.symm) hw
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), h⟩

/-- The finite classification holds without importing external certificates. -/
theorem complete : OrbitCount := by
  intro p hi hb
  let n : Wiring := fun t => (p t).trans (p 0).symm
  have ni : Function.Injective n := by
    intro s t he
    apply hi
    apply Equiv.Perm.ext
    intro i
    exact (p 0).symm.injective (DFunLike.congr_fun he i)
  have nb : Balanced n := by
    intro i j
    simpa [n, Equiv.symm_apply_eq] using hb i (p 0 j)
  obtain ⟨m,h⟩ := normalized ni nb (fun i => (p 0).symm_apply_apply i)
  choose f hf using h
  let L := Equiv.ofBijective m.left (Finite.injective_iff_bijective.mp
    (entry_injective m.u.1 m.u.2))
  let R := Equiv.ofBijective m.right (Finite.injective_iff_bijective.mp
    (entry_injective m.v.1 m.v.2))
  cases hm : m.reverse
  · have key : ∀ s, wire m.layout s =
        (L.trans (p (f s))).trans (R.trans (p 0)).symm := by
      intro s
      apply frame
      intro i
      have eq := hf s i
      simp only [matchesRow, hm, Bool.false_eq_true, if_false, n,
        Equiv.trans_apply, Equiv.symm_apply_eq] at eq
      exact eq
    obtain ⟨σ,hσ⟩ := order f (relabel p L (R.trans (p 0)).symm) key
    exact ⟨m.layout, σ, L, (R.trans (p 0)).symm, Or.inl (funext hσ)⟩
  · have key : ∀ s, wire m.layout s =
        ((L.trans (p 0)).trans (p (f s)).symm).trans R.symm := by
      intro s
      apply frame
      intro i
      apply (p (f s)).symm_apply_eq.mpr
      have eq := hf s i
      simp only [matchesRow, hm, if_true, n, Equiv.trans_apply, Equiv.symm_apply_eq] at eq
      exact eq.symm
    obtain ⟨σ,hσ⟩ := order f
      (relabel (fun t => (p t).symm) (L.trans (p 0)) R.symm) key
    exact ⟨m.layout, σ, L.trans (p 0), R.symm, Or.inr (funext hσ)⟩

end Orbit

end Four

end ConicDetection
