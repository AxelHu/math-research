import CutOverlaps.AtlasEscape
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import ProjectiveMultipliers.Conjugating

/-! The homogeneous Zariski hypothesis supplies the four nonzero entries needed in any given eigenbasis. -/

noncomputable section
open Set Filter Matrix ProjectiveMultipliers
open scoped Classical ComplexConjugate
namespace CutOverlaps.Connector

open MvPolynomial
abbrev PolynomialTest := MvPolynomial (Fin 2 × Fin 2) ℂ

def test (p : PolynomialTest) (A : Lift) : ℂ :=
  eval (fun ij => mat A ij.1 ij.2) p

def ProjectivelyDense (H : Subgroup Lift) : Prop :=
  ∀ (p : PolynomialTest) (d : ℕ), p.IsHomogeneous d →
    (∀ A ∈ H, test p A = 0) → ∀ A, test p A = 0

private def line (P : Lift) (i j : Fin 2) : PolynomialTest :=
  ∑ b, ∑ a, C (mat P⁻¹ i a) * X (a,b) * C (mat P b j)

private theorem linear (P : Lift) (i j : Fin 2) : (line P i j).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro b _
  apply IsHomogeneous.sum
  intro a _
  exact (isHomogeneous_C_mul_X _ _).mul (isHomogeneous_C _ _)

private theorem line_value (P A : Lift) (i j : Fin 2) :
    test (line P i j) A = mat (P⁻¹*A*P) i j := by
  simp only [test,line,map_add,map_mul,eval_C,eval_X,mat,SpecialLinearGroup.coe_mul,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

private def window (P : Lift) : PolynomialTest :=
  line P 0 0 * line P 0 1 * line P 1 0 * line P 1 1

private theorem window_open (P A : Lift) :
    test (window P) A ≠ 0 ↔ ∀ i j, mat (P⁻¹*A*P) i j ≠ 0 := by
  have mul (p q : PolynomialTest) : test (p*q) A = test p A * test q A := map_mul _ _ _
  simp only [window,mul,line_value,mul_ne_zero_iff]
  rw [Fin.forall_fin_two,Fin.forall_fin_two,Fin.forall_fin_two]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem ProjectivelyDense.full {H : Subgroup Lift} (dense : ProjectivelyDense H) (P : Lift) :
    ∃ W ∈ H, ∀ i j, mat (P⁻¹*W*P) i j ≠ 0 := by
  let A : Lift := ⟨!![1,1;1,2],by norm_num [Matrix.det_fin_two]⟩
  have homogeneous : (window P).IsHomogeneous 4 :=
    (((linear P 0 0).mul (linear P 0 1)).mul (linear P 1 0)).mul (linear P 1 1)
  by_contra never
  have zero : ∀ W ∈ H, test (window P) W = 0 := fun W hW =>
    by_contradiction fun ne => never ⟨W,hW,(window_open P W).mp ne⟩
  apply (window_open P (P*A*P⁻¹)).mpr _ (dense _ _ homogeneous zero _)
  simp only [←mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]
  norm_num [Fin.forall_fin_two,A,mat]

end CutOverlaps.Connector
end

/-! The original expanding eigenvalue condition gives a nonreal squared trace, without any prescribed choice of coordinates. -/

noncomputable section
open Set Filter Matrix ProjectiveMultipliers
open scoped Classical ComplexConjugate
namespace CutOverlaps.Connector

/-- On SL(2,ℂ) the other eigenvalue is automatically the inverse. -/
def ExpandingTwist (H : Subgroup Lift) : Prop :=
  ∃ Z ∈ H, ∃ z : ℂ, 1 < ‖z‖ ∧ (z^2).im ≠ 0 ∧
    ∃ v : Vec, v ≠ 0 ∧ mat Z *ᵥ v = z • v

theorem eigen_trace {Z : Lift} {z : ℂ} {v : Vec}
    (nz : z ≠ 0) (hv : v ≠ 0) (e : mat Z *ᵥ v = z • v) :
    (mat Z).trace = z+z⁻¹ := by
  let M := mat Z - z • (1 : Mat)
  have ev : M *ᵥ v = 0 := by rw [show M = _ from rfl,sub_mulVec,smul_mulVec,one_mulVec,e,sub_self]
  have zero : M.det • v = 0 := by
    have k := congrArg (fun w : Vec => M.adjugate *ᵥ w) ev
    dsimp only at k
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at k
    exact k
  have det := (smul_eq_zero.mp zero).resolve_right hv
  have one : (mat Z).det = 1 := SpecialLinearGroup.det_coe Z
  norm_num [M,det_fin_two,one_apply] at det
  rw [det_fin_two] at one
  rw [trace_fin_two]
  apply mul_right_cancel₀ nz
  rw [add_mul z,inv_mul_cancel₀ nz]
  linear_combination one - det

theorem twisted_square {u : ℂ} (large : 1 < ‖u‖) (twist : u.im ≠ 0) :
    2+u+u⁻¹ ≠ conj (2+u+u⁻¹) := by
  intro h
  have nz : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans large)
  have bar : conj u ≠ 0 := by simpa using nz
  rw [map_add,map_add,map_ofNat,map_inv₀] at h
  have bad : (u-conj u)*(u*conj u-1) = 0 := by
    field_simp at h
    linear_combination h
  have diff : u ≠ conj u := Ne.symm (mt Complex.conj_eq_iff_im.mp twist)
  have test := sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_left (sub_ne_zero.mpr diff))
  have m := congrArg norm test
  rw [norm_mul,Complex.norm_conj,norm_one] at m
  exact (one_lt_mul_of_lt_of_le large large.le).ne' m

theorem ExpandingTwist.trace {H : Subgroup Lift} (h : ExpandingTwist H) :
    ∃ Z ∈ H, traceSq Z ≠ conj (traceSq Z) := by
  obtain ⟨Z,hZ,z,large,twist,v,hv,h⟩ := h
  have nz := norm_pos_iff.mp (zero_lt_one.trans large)
  have eq : traceSq Z = 2 + z^2 + (z^2)⁻¹ := by
    rw [traceSq,eigen_trace nz hv h]
    field_simp
    ring
  refine ⟨Z,hZ,?_⟩
  rw [eq]
  exact twisted_square (by rw [norm_pow]; exact one_lt_pow₀ large (by decide)) twist

end CutOverlaps.Connector
end

/-! Section 5.2.3 with projective Zariski density and an expanding eigenvalue in the original, not a chosen, coordinate system. -/

noncomputable section
open Set Filter Matrix ProjectiveMultipliers
open scoped Classical ComplexConjugate
namespace CutOverlaps.Connector

/-- The connector table is chosen before either of the two projective maps. -/
def Table (S : Set Lift) : Prop :=
  ∃ T : Set Lift, T ⊆ S ∧ T.Finite ∧ T.ncard ≤ 135 ∧
    ∀ X Y : Lift, distinct X Y → ∃ t ∈ T,
      traceSq (X*t) ≠ conj (traceSq (X*t)) ∧ noCommonLine (X*t) (Y*t)

theorem in_basis {H : Subgroup Lift} {A : Lift} (P : Lift) (h : A ∈ H) :
    P⁻¹*A*P ∈ inBasis H P := by
  change P*(P⁻¹*A*P)*P⁻¹ ∈ H
  simpa only [←mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using h

theorem witnesses {H : Subgroup Lift} (d : ProjectivelyDense H) (t : ExpandingTwist H) :
    ∃ P : Lift, Nonempty (Data (inBasis H P)) := by
  obtain ⟨Z,hZ,ne⟩ := t.trace
  obtain ⟨P,z,l,r,diag⟩ := eigenbasis Z ne
  obtain ⟨W,hW,full⟩ := d.full P
  exact ⟨P,⟨⟨_,_,z,in_basis P hZ,in_basis P hW,diag,full,l,r⟩⟩⟩

theorem positive (S : Subsemigroup Lift) (live : (S : Set Lift).Nonempty)
    (dense : ProjectivelyDense (Subgroup.closure (S : Set Lift)))
    (twist : ExpandingTwist (Subgroup.closure (S : Set Lift))) : Table S := by
  obtain ⟨P,⟨D⟩⟩ := witnesses dense twist
  obtain ⟨T,hT,hfin,hsize,h⟩ := matrix_table S live
  refine ⟨T,hT,hfin,hsize,?_⟩
  intro X Y hd
  obtain ⟨u,v,hu,hv,hsuff⟩ := test_suffices hd
  obtain ⟨a,ha,nz⟩ := h X u v (probe_in_basis D X hu hv)
  exact ⟨a,ha,hsuff a nz⟩

end CutOverlaps.Connector
end

/-! Conjugation of the length layers preserves every spelling. In particular the signed length-zero subgroup transforms equivariantly. -/

noncomputable section
open Set Filter Matrix ProjectiveMultipliers
open scoped Classical ComplexConjugate
namespace CutOverlaps.Connector

def transform (L : Layers Lift) (P : Lift) : Layers Lift where
  level n := (MulAut.conj P) ⁻¹' L.level n
  concat := by
    intro i j x y hi hj
    rw [mem_preimage,map_mul]
    exact L.concat hi hj
  full := by
    obtain ⟨N,h⟩ := L.full
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨x,hx⟩ := h n hn
    refine ⟨(MulAut.conj P).symm x,?_⟩
    rw [mem_preimage,MulEquiv.apply_symm_apply]
    exact hx

variable {L : Layers Lift} {P : Lift}

theorem into_layers :
    inBasis (Subgroup.closure (⋃ n, L.level n)) P ≤ underlying (transform L P) := by
  have inc : Subgroup.closure (⋃ n, L.level n) ≤ (underlying (transform L P)).comap
      (MulAut.conj P).symm.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨n,hx⟩ := Set.mem_iUnion.mp hx
    have entry : (MulAut.conj P).symm x ∈ (transform L P).level n := by
      change MulAut.conj P ((MulAut.conj P).symm x) ∈ L.level n
      rwa [MulEquiv.apply_symm_apply]
    exact ⟨n,0,Signed.step entry⟩
  intro x hx
  have val : (MulAut.conj P).symm (MulAut.conj P x) ∈ underlying (transform L P) := inc hx
  rwa [MulEquiv.symm_apply_apply] at val

theorem signed_map {x : Lift} {d e : ℕ} (w : Signed (transform L P) x d e) :
    Signed L (MulAut.conj P x) d e := by
  induction w with
  | one => rw [map_one]; exact Signed.one
  | step h => exact Signed.step h
  | inv _ t => rw [map_inv]; exact Signed.inv t
  | mul _ _ s t => rw [map_mul]; exact Signed.mul s t

theorem into_balanced (Q : Lift) :
    inBasis (balanced (transform L P)) Q ≤ inBasis (balanced L) (P*Q) := by
  intro g hg
  change ∃ n, Signed (transform L P) (MulAut.conj Q g) n n at hg
  change ∃ n, Signed L (MulAut.conj (P*Q) g) n n
  obtain ⟨n,m⟩ := hg
  rw [map_mul,MulAut.mul_apply]
  exact ⟨n,signed_map m⟩

theorem weaken {H K : Subgroup Lift} (D : Data H) (le : H ≤ K) :
    Nonempty (Data K) :=
  ⟨⟨D.Z,D.W,D.z,le D.hZ,le D.hW,D.diag,D.full,D.large,D.twist⟩⟩

theorem layered (L : Layers Lift)
    (dense : ProjectivelyDense (Subgroup.closure (⋃ n, L.level n)))
    (twist : ExpandingTwist (Subgroup.closure (⋃ n, L.level n))) :
    ∃ N, ∀ n ≥ N, Table (L.level n) := by
  obtain ⟨P,⟨D⟩⟩ := witnesses dense twist
  obtain ⟨A⟩ := weaken D into_layers
  obtain ⟨Q,⟨E⟩⟩ := balanced_data (transform L P) A
  obtain ⟨F⟩ := weaken E (into_balanced Q)
  exact exact_length_of_probe L (fun X _ _ => probe_in_basis F X)

end CutOverlaps.Connector
end

/-! Section 5.2.4 for the actual length layers, even when a matrix admits multiple spellings. -/

noncomputable section
open Set Filter Matrix ProjectiveMultipliers
open scoped Classical ComplexConjugate
namespace CutOverlaps.Connector

/-- Lengths of spellings, not of distinct group elements. The gcd hypothesis may be
witnessed by an arbitrary subcollection, including a fixed finite list of generators. -/
theorem prescribed (D : ℕ → Set Lift)
    (concat : ∀ {i j A B}, A ∈ D i → B ∈ D j → A*B ∈ D (i+j))
    (s : Set ℕ) (hit : ∀ n ∈ s, (D n).Nonempty) (gcd : Nat.setGcd s = 1)
    (dense : ProjectivelyDense (Subgroup.closure (⋃ n, D n)))
    (twist : ExpandingTwist (Subgroup.closure (⋃ n, D n))) :
    ∃ N, ∀ n ≥ N, Table (D n) := by
  obtain ⟨k,fills⟩ := Spelling.padding concat s hit
  rw [gcd] at fills
  let L : Layers Lift := ⟨D,concat,k,fun n hn => fills n hn (one_dvd _)⟩
  exact layered L dense twist

end CutOverlaps.Connector
end
