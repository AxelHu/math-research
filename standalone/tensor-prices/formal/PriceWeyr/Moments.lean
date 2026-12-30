module

public import PriceWeyr.Blind

/-!
# Permutation moments of the normalized tensor

The eight entries are indexed by four channels and two readers. The
coefficient field may be any characteristic-zero field with involution,
including the complex numbers. Both sides of the moment contraction
are expanded as an explicit sum over all assignments.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

universe u
variable {H J : Type} {V W : Type u} [AddCommGroup V] [Module Bit V]
  [AddCommGroup W] [Module Bit W]

/-- Relabeling rows does not change the match count. -/
theorem reindex (A : Module.End Bit V) (σ : System H) (e : H ≃ J) :
    matchCount A σ = matchCount A (fun a => e.permCongr (σ a)) := by
  apply Nat.card_congr
  apply (e.arrowCongr (Equiv.refl (V × V))).subtypeEquiv
  intro r
  simp only [Good, Matched, output, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · exact fun h a i => h a (e.symm i)
  · intro h a i
    simpa only [Equiv.symm_apply_apply] using h a (e i)

/-- Recover the two free letters from an assignment. -/
def decode (x : Reader → V) : V × V := (x (.x,false), x (.y,false))

def word (A : Module.End Bit V) (p : V × V) (a : Reader) : V := letter A a.1 p

theorem decode_word (A : Module.End Bit V) (p : V × V) : decode (word A p) = p := rfl

def Supported (A : Module.End Bit V) (x : Reader → V) : Prop := word A (decode x) = x

def permute (σ : System H) (r : H → Reader → V) (i : H) (a : Reader) : V := r (σ a i) a

def Survives (A : Module.End Bit V) (σ : System H) (r : H → Reader → V) : Prop :=
  ∀ i, Supported A (r i) ∧ Supported A (permute σ r i)

def matchEquiv (A : Module.End Bit V) (σ : System H) :
    {r // Good A σ r} ≃ {z // Survives A σ z} where
  toFun r := ⟨fun i => word A (r.val i), fun i =>
    ⟨rfl,funext fun a => (r.property a i).symm⟩⟩
  invFun z := ⟨fun i => decode (z.val i), by
    intro a i
    exact (congrFun (z.property (σ a i)).1 a).trans (congrFun (z.property i).2 a).symm⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (funext fun i => (z.property i).1)

variable (K : Type*) [Field K] [StarRing K]

/-- The array of the normalized eight-party state. -/
def tensor (A : Module.End Bit V) (x : Reader → V) : K := by
  classical
  exact if Supported A x then (Nat.card V : K)⁻¹ else 0

/-- The permutation contraction with one permutation per reader. -/
def moment [Finite V] [Fintype H] (A : Module.End Bit V) (σ : System H) : K := by
  classical
  let _ := Fintype.ofFinite V
  exact ∑ z : H → Reader → V,
    ∏ i, tensor K A (z i) * star (tensor K A (permute σ z i))

theorem moment_formula [Finite V] [Fintype H] (A : Module.End Bit V) (σ : System H) :
    moment K A σ = (matchCount A σ : K) * ((Nat.card V : K)⁻¹)^(2 * Fintype.card H) := by
  classical
  let _ := Fintype.ofFinite V
  have term (z : H → Reader → V) :
      (∏ i, tensor K A (z i) * star (tensor K A (permute σ z i))) =
        if Survives A σ z then ((Nat.card V : K)⁻¹)^(2 * Fintype.card H) else 0 := by
    split
    · rename_i h
      rw [pow_mul, sq, ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [tensor,(h i).1,(h i).2]
    · rename_i hn
      unfold Survives at hn
      obtain ⟨i,hi⟩ := not_forall.mp hn
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      by_cases he : Supported A (z i)
      · simp [tensor,show ¬ Supported A (permute σ z i) from fun hs => hi ⟨he,hs⟩]
      · simp [tensor,he]
  unfold moment
  simp only [term]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,matchCount,Nat.card_congr (matchEquiv A σ),
    Nat.card_eq_fintype_card (α := {z // Survives A σ z}), Fintype.card_subtype]

variable [CharZero K] [Finite V] [Finite W]

/-- In particular the one-row contraction is one. -/
theorem normalized [Fintype H] (A : Module.End Bit V) :
    moment K A (fun _ => Equiv.refl H) = 1 := by
  have hg : ∀ r, Good A (fun _ => Equiv.refl H) r := fun _ _ _ => rfl
  have hp : (Nat.card V : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [moment_formula,matchCount,Nat.card_congr (Equiv.subtypeUnivEquiv hg), Nat.card_fun,
    Nat.card_prod, Nat.card_eq_fintype_card (α := H), ← sq, ← pow_mul, Nat.cast_pow, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ hp)

theorem moment_eq_iff [Fintype H] (A : Module.End Bit V) (B : Module.End Bit W)
    (eq : Nat.card V = Nat.card W) (σ : System H) :
    moment K A σ = moment K B σ ↔ matchCount A σ = matchCount B σ := by
  have hp : (Nat.card W : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [moment_formula,moment_formula,eq,mul_left_inj' (pow_ne_zero _ (inv_ne_zero hp)),Nat.cast_inj]

/-- Replace arbitrary finite row types by the standard Fin k and
counts by scalar moments at equal size. -/
theorem sameAll_iff (A : Module.End Bit V) (B : Module.End Bit W)
    (eq : Nat.card V = Nat.card W) (h : ℕ) :
    SameAll h A B ↔ ∀ k : ℕ, 0 < k → k ≤ h+1 →
      ∀ σ : System (Fin k), moment K A σ = moment K B σ := by
  constructor
  · intro hs k hp hk σ
    exact (moment_eq_iff K A B eq σ).mpr
      (hs _ (by simpa using hp) (by simpa using hk) σ)
  · intro hm I _ hp hk σ
    rw [reindex A σ (Fintype.equivFin I), reindex B σ (Fintype.equivFin I)]
    exact (moment_eq_iff K A B eq _).mp (hm _ hp hk _)

open Binary Blocks

/-- The observation relation in terms of ordinary normalized moments,
with no quantification over arbitrary row types in this formulation. -/
theorem observed_iff (x y : Family Label) (h : ℕ) :
    Observed h x y ↔
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module Bit E) (_ : Finite E)
        (T : Module.End Bit E)
        (F : Type) (_ : AddCommGroup F) (_ : Module Bit F) (_ : Finite F)
        (U : Module.End Bit F),
      Regular T ∧ Regular U ∧ Presents T (heights x) ∧ Presents U (heights y) ∧
        Module.finrank Bit E = Module.finrank Bit F ∧
        ∀ k : ℕ, 0 < k → k ≤ h+1 → ∀ σ : System (Fin k), moment K T σ = moment K U σ := by
  constructor
  · rintro ⟨E,gE,mE,fE,T,F,gF,mF,fF,U,rt,ru,pt,pu,he,s⟩
    refine ⟨E,gE,mE,fE,T,F,gF,mF,fF,U,rt,ru,pt,pu,he,(sameAll_iff K T U ?_ h).mp s⟩
    rw [Module.natCard_eq_pow_finrank (K := Bit), Module.natCard_eq_pow_finrank (K := Bit)
      (V := F),he]
  · rintro ⟨E,gE,mE,fE,T,F,gF,mF,fF,U,rt,ru,pt,pu,he,s⟩
    refine ⟨E,gE,mE,fE,T,F,gF,mF,fF,U,rt,ru,pt,pu,he,(sameAll_iff K T U ?_ h).mpr s⟩
    rw [Module.natCard_eq_pow_finrank (K := Bit), Module.natCard_eq_pow_finrank (K := Bit)
      (V := F),he]

end PhasePrices.Weyr.Probe
