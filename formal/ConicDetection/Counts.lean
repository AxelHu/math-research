import ConicDetection.Reduction
import ConicDetection.Harmonic
import ConicDetection.Parameters

/-!
# Exact counting after projective normalization

An ordered chart factors as the product of an ordered initial triple and
the normalized locus. Forgetting the order then gives an upper bound on
the total number of effective eight-subsets. Generic multiplicities in
this last step are analyzed in the paper.
-/

namespace ConicDetection.Four

open Harmonic Finset

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] {l : Layout}

abbrev Ordering8 (F : Type*) := Fin 8 ↪ Option F
abbrev Marked (l : Layout) (F : Type*) [Field F] [DecidableEq F] :=
  {p : Ordering8 F // Chart l (cross p)}

def initial (p : Ordering8 F) : Triple F :=
  ⟨fun i => p (Fin.castLE (by decide : 3 ≤ 8) i), by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val 8) (p.injective he))⟩

omit [DecidableEq F] [Fintype F] in
private theorem pts_injective : Function.Injective (Sites.pts (F := F)) := by
  rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ he
  have h (i : Fin 7) := Option.some.inj (congrFun he i.succ)
  have ha : a = a' := h 2
  have hb : b = b' := h 3
  have hc : c = c' := h 4
  have hd : d = d' := h 5
  have he' : e = e' := h 6
  subst a' b' c' d' e'
  rfl

def split (p : Marked l F) : Triple F × Locus l F :=
  (initial p.val, ⟨cross p.val, (cross_sites p.val.injective).2, p.property⟩)

theorem split_bijective : Function.Bijective (split (l := l) (F := F)) := by
  constructor
  · rintro ⟨p,hp⟩ ⟨u,hu⟩ he
    have ht : initial p = initial u := (Prod.mk.inj he).1
    have hq : cross p = cross u := congrArg Subtype.val (Prod.mk.inj he).2
    have h0 : p 0 = u 0 := DFunLike.congr_fun ht 0
    have h1 : p 1 = u 1 := DFunLike.congr_fun ht 1
    have h2 : p 2 = u 2 := DFunLike.congr_fun ht 2
    have hh := (cross_sites p.injective).1
    rw [hq, (cross_sites u.injective).1, h0, h1, h2] at hh
    have hg := normalization_det (u.injective.ne (by decide : (0 : Fin 8) ≠ 1))
      (u.injective.ne (by decide : (0 : Fin 8) ≠ 2)) (u.injective.ne (by decide : (1 : Fin 8) ≠ 2))
    apply Subtype.ext
    exact Function.Embedding.ext fun i => (Frame.injective _ hg) (congrFun hh.symm i)
  · rintro ⟨t,⟨q,hq,hl⟩⟩
    let g := normalization (t 0) (t 1) (t 2)
    have ht := t.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    have hu := t.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    have hv := t.injective.ne (by decide : (1 : Fin 3) ≠ 2)
    obtain ⟨h0,h1,h2⟩ := normalizes ht hu hv
    let e := Equiv.ofBijective g.act
      (Finite.injective_iff_bijective.mp (g.injective (normalization_det ht hu hv)))
    let p : Ordering8 F := ⟨e.symm ∘ q.pts, e.symm.injective.comp hq⟩
    have h (i : Fin 8) : g.act (p i) = q.pts i := e.apply_symm_apply (q.pts i)
    have hp0 : p 0 = t 0 := e.injective ((h 0).trans h0.symm)
    have hp1 : p 1 = t 1 := e.injective ((h 1).trans h1.symm)
    have hp2 : p 2 = t 2 := e.injective ((h 2).trans h2.symm)
    have hx : cross p = q := by
      apply pts_injective
      rw [(cross_sites p.injective).1, hp0, hp1, hp2]
      exact funext h
    refine ⟨⟨p,hx ▸ hl⟩, Prod.ext ?_ (Subtype.ext hx)⟩
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2

theorem marked_card (l : Layout) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Nat.card (Marked l F) =
      (Fintype.card F + 1).descFactorial 3 * Nat.card (Locus l F) := by
  rw [Nat.card_congr (Equiv.ofBijective split split_bijective), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Triple F), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_option]


abbrev Marks (F : Type*) [Field F] [DecidableEq F] :=
  Marked .H F ⊕ Marked .I F ⊕ Marked .J F ⊕ Marked .K F

def underlying : Marks F → Finset (Option F)
  | .inl p | .inr (.inl p) | .inr (.inr (.inl p)) | .inr (.inr (.inr p)) =>
    univ.image p.val

abbrev DetectedSets (ψ : AddChar F ℂ) :=
  {s : Finset (Option F) // ∃ p : Ordering8 F, univ.image p = s ∧
    ∃ π τ : Fin 8 → Equiv.Perm (Fin 4), Effective p π τ ψ}

theorem mark_exists (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (s : DetectedSets ψ) :
    ∃ m : Marks F, underlying m = s.val := by
  obtain ⟨p,hs,hp⟩ := s.property
  obtain ⟨l,σ,h⟩ := (eight_site_criterion hF hψ p.injective).mp hp
  let u : Ordering8 F := σ.toEmbedding.trans p
  have he : univ.image u = s.val := by
    rw [← hs]
    ext x
    simp only [mem_image, mem_univ, true_and, u, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i, congrArg p (σ.apply_symm_apply i)⟩
  cases l with
  | H => exact ⟨.inl ⟨u,h⟩, he⟩
  | N => exact False.elim h
  | I => exact ⟨.inr (.inl ⟨u,h⟩), he⟩
  | J => exact ⟨.inr (.inr (.inl ⟨u,h⟩)), he⟩
  | K => exact ⟨.inr (.inr (.inr ⟨u,h⟩)), he⟩

/-- A uniform finite bound before correcting for the multiplicity of marks. -/
theorem eight_set_bound (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    Nat.card (DetectedSets ψ) ≤
      (Fintype.card F + 1).descFactorial 3 * (Fintype.card F^3 + 3 * Fintype.card F^2) := by
  choose f hf using mark_exists hF hψ
  have hi : Function.Injective f := by
    intro s t he
    exact Subtype.ext ((hf s).symm.trans ((congrArg underlying he).trans (hf t)))
  refine (Nat.card_le_card_of_injective f hi).trans ?_
  rw [Marks, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  simp only [marked_card, ← mul_add]
  apply Nat.mul_le_mul_left
  obtain ⟨hh,hi',hj,hk⟩ := locus_bounds F
  exact (Nat.add_le_add hh (Nat.add_le_add hi' (Nat.add_le_add hj hk))).trans_eq (by ring)

end ConicDetection.Four
