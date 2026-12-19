import SemifieldMarkers.FiniteGeometry
import SemifieldMarkers.FourierMixing

namespace SemifieldMarkers.FiniteGeometry

open scoped LinearAlgebra.Projectivization

variable {k U V Z W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W]

abbrev NZDir (H : Submodule k U) := {h : H // h ≠ 0}

noncomputable def fromProjective {H : Submodule k U} (i : Directions H) (c : kˣ) : NZDir H :=
  ⟨(c:k) • i.rep,smul_ne_zero c.ne_zero i.rep_nonzero⟩

noncomputable def allDirectionEquiv (H : Submodule k U) : Directions H × kˣ ≃ NZDir H := by
  refine Equiv.ofBijective (fun z => fromProjective z.1 z.2) ⟨?_,?_⟩
  · rintro ⟨i,c⟩ ⟨j,d⟩ he
    have h : (c:k) • i.rep = (d:k) • j.rep :=
      congrArg Subtype.val he
    have h' : (c:k) • direction i = (d:k) • direction j := congrArg Subtype.val h
    have hi := direction_unique i j c.val d.val c.ne_zero d.ne_zero h'
    subst j
    refine Prod.ext (show i=i from rfl) ?_
    apply Units.ext
    have hz : (c.val-d.val) • i.rep = 0 := by rw [sub_smul,h,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right i.rep_nonzero)
  · intro h
    let i := Projectivization.mk k h.val h.property
    obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep k h.val h.property
    refine ⟨(i,c⁻¹),Subtype.ext ?_⟩
    change ((c⁻¹:kˣ):k) • i.rep = h.val
    have hc' : (c:k) • h.val = i.rep := hc
    rw [← hc',smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

noncomputable instance (H : Submodule k U) [Finite U] : Fintype (NZDir H) :=
  Fintype.ofFinite _

variable (g : Graphs k U V Z W)
variable {p a b t s q : ℕ} [Fact p.Prime]
variable [Algebra (ZMod p) k] [Module (ZMod p) V]
variable [FiniteDimensional k V] [FiniteDimensional k W]
variable (cfg : Marking (k := k) (U := U) (V := V) p a b t s q)

noncomputable def fullCentre (h : NZDir g.H) (y : U) : V :=
  upperCentre g.B g.F g.J g.L g.C g.hJ g.hdim g.hB y h.val.val
    (fun e => h.property (Subtype.ext e))

theorem fullCentre_projective (i : Directions g.H) (c : kˣ) (y : U) :
    fullCentre g (fromProjective i c) y = centre g i y := by
  exact upper_centre_scale g.B g.F g.J g.L g.C g.hJ g.hdim g.hB y (direction i)
    (direction_ne_zero i) c.val c.ne_zero

noncomputable def fullFilter (y : U) (h : NZDir g.H) : Fin t → ZMod p :=
  filterOf cfg (fullCentre g h y)

noncomputable def GoodFull : Set (U × NZDir g.H) :=
  {w | w.1 ∈ cfg.keepLow ∧ fullFilter g cfg w.1 w.2 ∈ cfg.keepHigh}

noncomputable def goodFullEquiv : GoodCentre g cfg × kˣ ≃ GoodFull g cfg := by
  let f : (Directions g.H × U) × kˣ ≃ U × NZDir g.H :=
    { toFun := fun z => (z.1.2,allDirectionEquiv g.H (z.1.1,z.2))
      invFun := fun z => (( (allDirectionEquiv g.H).symm z.2 |>.1,z.1),
          (allDirectionEquiv g.H).symm z.2 |>.2)
      left_inv := by rintro ⟨⟨i,y⟩,c⟩; simp only [Equiv.symm_apply_apply]
      right_inv := by rintro ⟨y,h⟩; simp only [Prod.eta,Equiv.apply_symm_apply] }
  let e : {z : (Directions g.H × U) × kˣ // z.1 ∈ GoodCentre g cfg} ≃ GoodFull g cfg :=
    Equiv.subtypeEquiv f (by
      intro z
      change _ ↔ z.1.2 ∈ cfg.keepLow ∧
        fullFilter g cfg z.1.2 (fromProjective z.1.1 z.2) ∈ cfg.keepHigh
      rw [fullFilter,fullCentre_projective]
      rfl)
  exact
    ({ toFun := fun z => ⟨(z.1.val,z.2),z.1.property⟩
       invFun := fun z => (⟨z.val.1,z.property⟩,z.val.2)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
        GoodCentre g cfg × kˣ ≃ {z : (Directions g.H × U) × kˣ // z.1 ∈ GoodCentre g cfg}).trans e

theorem good_full_card : Nat.card (GoodFull g cfg) = Nat.card (GoodCentre g cfg) * Nat.card kˣ := by
  rw [← Nat.card_congr (goodFullEquiv g cfg),Nat.card_prod]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem full_dir_card [Finite U] :
    Nat.card (NZDir g.H) = Fintype.card (Directions g.H) * Nat.card kˣ := by
  rw [← Nat.card_congr (allDirectionEquiv g.H),Nat.card_prod,Fintype.card_eq_nat_card]


open SemifieldMarkers.Progressions

variable [IsScalarTower (ZMod p) k V]

/-- Real form of the geometric count, so the square-root Fourier error
can be substituted without rationality assumptions. -/
theorem finite_graph_bound_of_real_density [Finite U] [Finite V] [Finite W] {u : ℕ} (d : ℕ)
    (hTheta : ∀ i, (cfg.Theta i).totalDegree ≤ d)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b)
    [Nonempty (Directions g.H)]
    (δ : ℝ) (hGood : (Fintype.card (Directions g.H) : ℝ) * (Nat.card U : ℝ) * δ ≤
      (Nat.card (GoodCentre g cfg) : ℝ)) :
    ((Nat.card g.H : ℝ)-1)*(Nat.card U : ℝ)/((p:ℝ)^u-1) *
      (δ - (q:ℝ) * ((progressionCap p u (d*(2*t+s)) : ℝ)/(p:ℝ)^u)) ≤
        (Nat.card (Common g cfg) : ℝ) := by
  let D := Fintype.card (Directions g.H)
  let A := Nat.card U
  let G := Nat.card (GoodCentre g cfg)
  let x : ℚ := (G:ℚ)/((D:ℚ)*A)
  have hA : 0 < A := Nat.card_pos
  have hD : 0 < D := Fintype.card_pos
  have hPosQ : 0 < (D:ℚ)*(A:ℚ) := mul_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hA)
  have hPosR : 0 < (D:ℝ)*(A:ℝ) := mul_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hA)
  have hInput : (D:ℚ)*(A:ℚ)*x = (G:ℚ) := by
    dsimp only [x]
    field_simp
  have hR : δ ≤ (x:ℝ) := by
    rw [show (x:ℝ) = (G:ℝ)/((D:ℝ)*A) by simp only [x,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]]
    exact (le_div_iff₀ hPosR).2 (by simpa only [mul_comm δ] using hGood)
  have hOut := finite_graph_bound_of_density g cfg d hTheta hPsi hu hub x hInput.le
  have hOutReal :
      ((Nat.card g.H : ℝ)-1)*(Nat.card U : ℝ)/((p:ℝ)^u-1) *
        ((x:ℝ) - (q:ℝ)*((progressionCap p u (d*(2*t+s)) : ℝ)/(p:ℝ)^u)) ≤
          (Nat.card (Common g cfg) : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hOut
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,Rat.cast_pow] using hc
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hR _) ?_).trans hOutReal
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hH : (1:ℝ) ≤ (Nat.card g.H : ℝ) := by exact_mod_cast (show 1 ≤ Nat.card g.H from Nat.card_pos)
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hH) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (one_lt_pow₀ hp (Nat.ne_of_gt hu)).le)

omit [IsScalarTower (ZMod p) k V] in
theorem density_equivalence_full [Finite U] [Finite k] (δ : ℝ)
    (hGood : (Nat.card (NZDir g.H) : ℝ)*(Nat.card U : ℝ)*δ ≤
      (Nat.card (GoodFull g cfg) : ℝ)) :
    (Fintype.card (Directions g.H) : ℝ)*(Nat.card U : ℝ)*δ ≤
      (Nat.card (GoodCentre g cfg) : ℝ) := by
  rw [full_dir_card g,good_full_card g cfg,Nat.cast_mul,Nat.cast_mul] at hGood
  have h0 : 0 < (Nat.card kˣ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  apply (mul_le_mul_iff_of_pos_right h0).mp
  convert hGood using 1; ring


open SemifieldMarkers.FourierMixing

/-- The original finite-graph conclusion from the two correlation
bounds needed in its mixing argument. The pencil analysis bounds the
number of exceptional partners; the character-sum estimate controls
the remaining correlations. Neither is postulated as a difference bound. -/
theorem finite_graph_bound_of_pair_correlations [Fintype U] [Finite V] [Finite W] {u : ℕ} (d : ℕ)
    (hTheta : ∀ i, (cfg.Theta i).totalDegree ≤ d)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b)
    [Nonempty (Directions g.H)]
    (bad : AddChar (Fin t → ZMod p) ℂ → NZDir g.H → Finset (NZDir g.H))
    (K η : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hCount : ∀ χ, χ ≠ 0 → ∀ h', ((bad χ h').card : ℝ) ≤ K)
    (hCorr : ∀ χ, χ ≠ 0 → ∀ h h', h ∉ bad χ h' →
      ‖corr (fullFilter g cfg) χ h h'‖ ≤ (Fintype.card U : ℝ)*η) :
    let α := (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ)
    let β := (Nat.card cfg.keepHigh : ℝ)/(p:ℝ)^t
    let ε := K/(Nat.card (NZDir g.H) : ℝ)+η
    ((Nat.card g.H : ℝ)-1)*(Nat.card U : ℝ)/((p:ℝ)^u-1) *
      (α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (q:ℝ) *
        ((progressionCap p u (d*(2*t+s)) : ℝ)/(p:ℝ)^u)) ≤
        (Nat.card (Common g cfg) : ℝ) := by
  classical
  letI : Finite k := Finite.of_equiv _ cfg.scalar.toEquiv
  letI : Nonempty (NZDir g.H) := ⟨fromProjective (Classical.choice (inferInstance : Nonempty (Directions g.H))) 1⟩
  let α := (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ)
  let β := (Nat.card cfg.keepHigh : ℝ)/(p:ℝ)^t
  let ε := K/(Nat.card (NZDir g.H) : ℝ)+η
  let δ := α*β - Real.sqrt (α*β*(p:ℝ)^t*ε)
  have hCard : Fintype.card (Fin t → ZMod p) = p^t := vec_card
  have hMixed : mixedCountR cfg.keepLow cfg.keepHigh (fullFilter g cfg) =
      (Nat.card (GoodFull g cfg) : ℝ) :=
    mixedCount_card cfg.keepLow cfg.keepHigh (fullFilter g cfg)
  have hMix :
      |(Nat.card (GoodFull g cfg) : ℝ)/((Nat.card U : ℝ)*(Nat.card (NZDir g.H) : ℝ))-α*β| ≤
        Real.sqrt (α*β*(p:ℝ)^t*ε) := by
    simpa only [hMixed,sumInd_card,Fintype.card_eq_nat_card (α := U),
      Fintype.card_eq_nat_card (α := NZDir g.H), hCard,Nat.cast_pow,α,β,ε] using
        abs_mixing_of_few_bad_pairs cfg.keepLow cfg.keepHigh (fullFilter g cfg)
          bad K η hK hη hCount hCorr
  have hl : δ ≤ (Nat.card (GoodFull g cfg) : ℝ)/
      ((Nat.card U : ℝ)*(Nat.card (NZDir g.H) : ℝ)) := by
    have h := (abs_le.mp hMix).1
    dsimp only [δ]
    linarith only [h]
  have hp : 0 < (Nat.card U : ℝ)*(Nat.card (NZDir g.H) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  have hδ : (Nat.card (NZDir g.H) : ℝ)*(Nat.card U : ℝ)*δ ≤
      (Nat.card (GoodFull g cfg) : ℝ) := by
    simpa only [mul_comm _ δ,mul_comm (Nat.card U : ℝ)] using (le_div_iff₀ hp).mp hl
  exact finite_graph_bound_of_real_density g cfg d hTheta hPsi hu hub δ
    (density_equivalence_full g cfg δ hδ)

end SemifieldMarkers.FiniteGeometry
