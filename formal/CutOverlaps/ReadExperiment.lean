import CutOverlaps.FiniteAngles

/-! Reading the word in a block at the origin recovers a
finite experiment. This also covers zero-length words. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Angles

variable {A : Type*} [MeasurableSpace A] (p : Process A)
    {c d : ℕ → ℤ} {k l m : ℕ}

theorem same_cuts (equal : ∀ i < k, c i = d i) :
    p.reference c k = p.reference d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Process.reference,Process.reference,
      ih (fun i h => equal i (by omega)),equal k (by omega)]

theorem last_piece (last : c k = ((m+l:ℕ):ℤ)) :
    (p.reference c (k+1)).map (block m l) = (p.reference c k).map (block m l) := by
  have e : block (A := A) m l ∘ splice ((m+l:ℕ):ℤ) = block m l ∘ Prod.fst := by
    funext z
    exact read_before_last z.1 z.2
  rw [Process.reference,last,Measure.map_map (measurable_block _ _) (measurable_splice _),e,
    ←Measure.map_map (measurable_block _ _) measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

def positionsOf (c : ℕ → ℤ) (k : ℕ) (i : Fin k) : ℕ := (c (i.val+1)).toNat

theorem positions_match (l : ℕ) (first : Avoid.FirstCut c 0 (k+1)) :
    ∀ i < k+1, c i = locations 0 (endAt l (positionsOf c k)) i := by
  rintro (_|i) hi
  · exact first.initial
  · have b := first.rest (i+1) (Nat.succ_pos _) hi
    rw [locations,endAt,dif_pos (show i < k by omega),positionsOf]
    simp only [Nat.zero_add]
    omega

theorem whole_reading (l : ℕ) (first : Avoid.FirstCut c 0 (k+1)) :
    (p.reference c (k+1)).map (block 0 l) = onWords p l (positionsOf c k) := by
  rw [same_cuts p (positions_match l first),pieces_at]
  rfl

omit [MeasurableSpace A] in
theorem screen_project {S : Set (Path A)} (reads : Screening m l S) :
    screen m (block m l '' S) = S := by
  ext x
  change (∃ y ∈ S, block m l y = block m l x) ↔ x ∈ S
  exact ⟨by rintro ⟨y,hy,e⟩; exact (reads y x e).mp hy,fun hx => ⟨x,hx,rfl⟩⟩

variable [MeasurableSingletonClass A] [Finite A]

theorem read_conditioned {S : Set (Path A)} (reads : Screening m l S) :
    angleLaw p c k S m l =
      ProbabilityTheory.cond ((p.reference c k).map (block m l)) (block m l '' S) := by
  ext U mU
  have mE := (Set.toFinite (block m l '' S)).measurableSet
  have mS := screen_measurable m (block m l '' S)
  rw [screen_project reads] at mS
  have pre : block m l ⁻¹' (block m l '' S) = S := screen_project reads
  rw [angleLaw,Measure.map_apply (measurable_block _ _) mU,ProbabilityTheory.cond_apply mS,
    ProbabilityTheory.cond_apply mE,Measure.map_apply (measurable_block _ _) mE,
    Measure.map_apply (measurable_block _ _) (mE.inter mU),preimage_inter,pre]

end CutOverlaps.Angles
