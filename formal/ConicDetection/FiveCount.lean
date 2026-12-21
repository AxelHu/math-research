import ConicDetection.Five

/-!
# Counting five-site wirings

A bijection with a six-label assignment and an independent four-way
choice retains the order of the two parties.
-/

namespace ConicDetection.Three

variable {F J : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ}
    [Fintype J] {p : J → Option F}

namespace Five

/-- The explicit encoding, with the second parameter indicating the
unique change or none for identical parties. -/
noncomputable def encoding (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) :
    Labeling J × Option (Fin 3) ≃
      {z : (J → S3) × (J → S3) // Effective p z.1 z.2 ψ} := by
  let f : Labeling J × Option (Fin 3) →
      {z : (J → S3) × (J → S3) // Effective p z.1 z.2 ψ} :=
    fun ⟨e,q⟩ => ⟨(firstPerm e, secondPerm e q), effective_pair hF hψ hp e q⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨e,q⟩ ⟨e',q'⟩ he
    have heq : (firstPerm e, secondPerm e q) = (firstPerm e', secondPerm e' q') :=
      congrArg Subtype.val he
    obtain ⟨h,h'⟩ := Prod.mk.inj heq
    obtain rfl := firstPerm_determines h
    rw [secondPerm_injective _ h']
  · rintro ⟨⟨π,τ⟩,h⟩
    obtain ⟨e,q,he,ht⟩ := of_pattern hn ((five_sites_iff hF hψ hn hp).mp h)
    exact ⟨(e,q), Subtype.ext (Prod.ext he ht)⟩

theorem labelings (hn : Fintype.card J = 5) : Nat.card (Labeling J) = 720 := by
  classical
  obtain ⟨e⟩ : Nonempty (Option J ≃ S3) := Fintype.card_eq.mp (by
    rw [Fintype.card_option, hn, Fintype.card_perm, Fintype.card_fin]
    decide)
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_option, hn]
  decide

theorem count_restricted (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p)
    (C : Option (Fin 3) → Prop) (D : (J → S3) × (J → S3) → Prop)
    (h : ∀ e : Labeling J, ∀ q, C q ↔ D (firstPerm e, secondPerm e q)) :
    Nat.card {z : (J → S3) × (J → S3) // Effective p z.1 z.2 ψ ∧ D z} =
      720 * Nat.card {q // C q} := by
  let a : (Labeling J × {q // C q}) ≃ {y : Labeling J × Option (Fin 3) // C y.2} :=
    { toFun := fun ⟨e,q⟩ => ⟨(e,q.val), q.property⟩
      invFun := fun y => (y.val.1, ⟨y.val.2,y.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b := (encoding hF hψ hn hp).subtypeEquiv (p := fun y => C y.2)
    (q := fun z => D z.val) (fun y => h y.1 y.2)
  let c := Equiv.subtypeSubtypeEquivSubtypeInter (fun z => Effective p z.1 z.2 ψ) D
  rw [← Nat.card_congr ((a.trans b).trans c), Nat.card_prod, labelings hn]

end Five

theorem five_sites_count (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) :
    Nat.card {z : (J → S3) × (J → S3) // Effective p z.1 z.2 ψ} = 2880 := by
  rw [← Nat.card_congr (Five.encoding hF hψ hn hp), Nat.card_prod,
    Five.labelings hn, Nat.card_eq_fintype_card]
  decide

theorem five_sites_count_equal (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) :
    Nat.card {z : (J → S3) × (J → S3) // Effective p z.1 z.2 ψ ∧ z.2 = z.1} = 720 := by
  rw [Five.count_restricted hF hψ hn hp (· = none) (fun z => z.2 = z.1) (by
    intro e q
    exact (Five.secondPerm_injective e).eq_iff.symm), Nat.card_eq_fintype_card]
  decide

theorem five_sites_count_different (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) :
    Nat.card {z : (J → S3) × (J → S3) // Effective p z.1 z.2 ψ ∧ z.2 ≠ z.1} = 2160 := by
  rw [Five.count_restricted hF hψ hn hp (· ≠ none) (fun z => z.2 ≠ z.1) (by
    intro e q
    exact not_congr (Five.secondPerm_injective e).eq_iff.symm), Nat.card_eq_fintype_card]
  decide

end ConicDetection.Three
