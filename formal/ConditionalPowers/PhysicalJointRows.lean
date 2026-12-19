import ConditionalPowers.MovingStrictDirections
import ConditionalPowers.EuclideanTailCap
import ConditionalPowers.StoppedFloorCells
import Mathlib.Tactic
noncomputable section
open Real Set Metric
namespace ConditionalPowers.PhysicalJointRows
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
abbrev E (k:ℕ):=EuclideanSpace ℝ (Fin k)
def put {k:ℕ} (y:Fin k→ℝ) (t:ℝ):Option (Fin k)→ℝ:=fun i=>i.elim t y

def join {k:ℕ} (P:F→L[ℝ](Fin k→ℝ)) (L:F→L[ℝ]ℝ) : F→L[ℝ](Option (Fin k)→ℝ) :=
  ContinuousLinearMap.pi (fun i=>i.elim L (fun j=>(ContinuousLinearMap.proj j).comp P))

def assemble (k:ℕ) : ((F→L[ℝ](Fin k→ℝ))×(F→L[ℝ]ℝ))→ₗ[ℝ](F→L[ℝ](Option (Fin k)→ℝ)) where
  toFun u:=join u.1 u.2
  map_add' u v:=by ext x i;cases i <;> rfl
  map_smul' c u:=by ext x i;cases i <;> rfl

/-- The compact family of *actual* joint observations of a moving
projection and every unit row in its kernel. No continuous basis
selection, no directions taken from the row space. -/
def family {k:ℕ} (S:Set (F→L[ℝ]E k)) : Set (F→L[ℝ](Option (Fin k)→ℝ)) :=
  (fun z:(F→L[ℝ]E k)×sphere (0:F) 1=>join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)) ''
    ((S ×ˢ univ)∩{z | z.1 z.2.val=0})
theorem compact {k:ℕ} (S:Set (F→L[ℝ]E k)) (hS:IsCompact S) : IsCompact (family S) := by
  let f:=fun z:(F→L[ℝ]E k)×sphere (0:F) 1=>((EuclideanTailCap.supMap k).comp z.1,innerSL ℝ z.2.val)
  have h₁:Continuous f:=by
    apply Continuous.prodMk
    · exact continuous_const.clm_comp continuous_fst
    · exact (innerSL ℝ).continuous.comp (continuous_subtype_val.comp continuous_snd)
  exact ((hS.prod isCompact_univ).inter_right MovingStrictDirections.closed_kernel).image
    ((assemble (F:=F) k).toContinuousLinearMap.continuous.comp h₁)

omit [FiniteDimensional ℝ F] in
/-- A terminal floor cell and its witness slab imply one physical
joint ball at parent/child resolution, for the *same* terminal prefix. -/
theorem cell_and_slab {k:ℕ} (P:F→L[ℝ]E k) (L:F→L[ℝ]ℝ) (x:F) (i:Fin k→ℤ) (a m M t:ℝ)
    (ha:0<a) (hm:0<m) (hM:a*m≤M) (hcell:StoppedFloorCells.tag (M • P x)=i) (hslab:|a*L x-t|≤m⁻¹) :
    ‖join ((EuclideanTailCap.supMap k).comp P) L x-put (fun j=>(i j:ℝ)/M) (t/a)‖≤1/(a*m) := by
  have hp:= (mul_pos ha hm).trans_le hM
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro q
  cases q with
  | none=>
    change |L x-t/a|≤1/(a*m)
    have H:a*(L x-t/a)=a*L x-t:=by field_simp
    rw [←H,abs_mul,abs_of_pos ha] at hslab
    apply (le_div_iff₀' ha).mpr at hslab
    convert hslab using 1; field_simp
  | some j=>
    have e:⌊M*(P x j)⌋=i j:=congrFun hcell j
    have lo:=Int.floor_le (M*P x j)
    have hi:=Int.lt_floor_add_one (M*P x j)
    rw [e] at lo hi
    change |P x j-(i j:ℝ)/M|≤1/(a*m)
    have he:M*(P x j-(i j:ℝ)/M)=M*P x j-i j:=by field_simp
    have hb:|M*(P x j-(i j:ℝ)/M)|≤1:=by rw [he,abs_of_nonneg (by linarith)];linarith
    rw [abs_mul,abs_of_pos hp] at hb
    exact ((le_div_iff₀' hp).mpr hb).trans (one_div_le_one_div_of_le (mul_pos ha hm) hM)
omit [FiniteDimensional ℝ F] in
theorem cell {k:ℕ} (P:F→L[ℝ]E k) (x:F) (i:Fin k→ℤ) (a m M:ℝ)
    (ha:0<a) (hm:0<m) (hM:a*m≤M) (hcell:StoppedFloorCells.tag (M • P x)=i) :
    ‖(EuclideanTailCap.supMap k) (P x)-(fun j=>(i j:ℝ)/M)‖≤1/(a*m) := by
  have h:=cell_and_slab P 0 x i a m M 0 ha hm hM hcell (by simp;positivity)
  have hpos : 0≤1/(a*m):=by positivity
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  exact fun j=>(pi_norm_le_iff_of_nonneg hpos).mp h (some j)
#print axioms compact
#print axioms cell_and_slab
end ConditionalPowers.PhysicalJointRows
