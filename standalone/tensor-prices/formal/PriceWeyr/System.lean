module

public import PriceWeyr.Minor

/-!
# All eight-reader permutation counts

The output of the first reader of each of the first two columns forces
the two output coordinates. We count assignments to the input rows,
including the equalities for all eight readers. This also gives a direct
equivalence with the two-table formulation.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

universe u
variable {H : Type} {n : ℕ}

inductive Channel where
  | x | y | sum | twist
  deriving Fintype, DecidableEq

abbrev Reader := Channel × Bool
abbrev System (H : Type) := Reader → Equiv.Perm H

variable {V W : Type u} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]

def letter (A : Module.End Bit V) (c : Channel) (v : V × V) : V :=
  match c with
  | .x => v.1
  | .y => v.2
  | .sum => v.1 + v.2
  | .twist => v.1 + A v.2

def output (σ : System H) (r : H → V × V) (i : H) : V × V :=
  ((r (σ (.x,false) i)).1, (r (σ (.y,false) i)).2)

def Matched (A : Module.End Bit V) (σ : System H) (r s : H → V × V) : Prop :=
  ∀ a i, letter A a.1 (r (σ a i)) = letter A a.1 (s i)

def Good (A : Module.End Bit V) (σ : System H) (r : H → V × V) : Prop :=
  Matched A σ r (output σ r)

def matchCount (A : Module.End Bit V) (σ : System H) : ℕ :=
  Nat.card {r // Good A σ r}

theorem forced {A : Module.End Bit V} {σ : System H} {r s : H → V × V}
    (h : Matched A σ r s) : output σ r = s :=
  funext fun i => Prod.ext (h (.x,false) i) (h (.y,false) i)

theorem both_tables (A : Module.End Bit V) (σ : System H) :
    matchCount A σ = Nat.card {p : (H → V × V) × (H → V × V) // Matched A σ p.1 p.2} := by
  apply Nat.card_congr
  exact { toFun := fun r => ⟨(r.val,output σ r.val), r.property⟩
          invFun := fun p => ⟨p.val.1, show Matched A σ p.val.1 (output σ p.val.1) by
            rw [forced p.property]
            exact p.property⟩
          left_inv := fun _ => rfl
          right_inv := fun p => Subtype.ext (Prod.ext rfl (forced p.property)) }

def Wiring.asSystem (σ : Wiring n) : System (Rows n)
  | (_,false) => Equiv.refl _
  | (.x,true) => σ.first
  | (.y,true) => σ.second
  | (.sum,true) => σ.third
  | (.twist,true) => σ.fourth

theorem Wiring.matchCount (A : Module.End Bit V) (σ : Wiring n) :
    Probe.matchCount A σ.asSystem = count A σ := by
  have he : Good A σ.asSystem = Pass A σ := by
    funext r
    apply propext
    constructor
    · exact fun h => ⟨h (.x,true), h (.y,true), h (.sum,true), h (.twist,true)⟩
    · rintro ⟨h₁,h₂,h₃,h₄⟩ ⟨c,d⟩ i
      cases d
      · rfl
      · cases c
        · exact h₁ i
        · exact h₂ i
        · exact h₃ i
        · exact h₄ i
  rw [Probe.matchCount,count,he]

/-- Counts at every order up to h+1, allowing different ambient spaces. -/
def SameAll (h : ℕ) (A : Module.End Bit V) (B : Module.End Bit W) : Prop :=
  ∀ (I : Type) [Fintype I], 0 < Fintype.card I → Fintype.card I ≤ h+1 →
    ∀ σ : System I, matchCount A σ = matchCount B σ

theorem SameAll.paired {h : ℕ} {A : Module.End Bit V} {B : Module.End Bit W}
    (p : SameAll h A B) (n : ℕ) (hn : 2 * n ≤ h) (σ : Wiring n) :
    count A σ = count B σ := by
  have hcard : Fintype.card (Rows n) = 2*n+1 := by rw [← Nat.card_eq_fintype_card,order]
  rw [← Wiring.matchCount, ← Wiring.matchCount]
  exact p _ (by omega) (by omega) _

end PhasePrices.Weyr.Probe
