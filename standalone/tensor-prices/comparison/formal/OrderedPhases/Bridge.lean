module

public import OrderedPhases.Third

@[expose] public section

/-!
# Exact ambient truncation and the incidence lattice

This connects the concrete cyclic extension to free cancellation,
the integer row lattice and the lower central series. Depth in the
lower central series and length in alternating pairs are distinct.
-/

namespace OrderedPhases.Translation

open SemidirectProduct

variable {X J D : Type*} [AddGroup D] [DecidableEq D] (L : J → X → D)

theorem read_inl (w : Word X) (j : J) :
    readWord (code L u) w j = inl (readWord (code L (symbol 0)) w j) := by
  rw [read_apply,read_apply,map_readWord]
  rfl

theorem read_iff (w : Word X) : readWord (code L u) w = 1 ↔ Cancels L w := by
  rw [← symbol_iff L 0,funext_iff,funext_iff]
  apply forall_congr'
  intro j
  rw [Pi.one_apply,Pi.one_apply,read_inl,← map_one
    (inl : Kernel D →* Ambient D),inl_inj]

theorem read_restore (w : Word X) (j : J) :
    restore 0 (readWord (code L (symbol 0)) w j) = readWord (rows L) w j := by
  rw [read_apply,read_apply,map_readWord]
  simp only [code,restore_symbol,rows]
  exact normalize (fun x => FreeGroup.of (L j x)) (FreeGroup.of 0) w

theorem kernel_iff [Fintype X] [DecidableEq X] [Fintype D] (w : Word X) :
    (∀ j, readWord (code L u) w j ∈ ⁅N D,N D⁆) ↔ count w ∈ relations L := by
  simp only [read_inl,inl_derived]
  refine ⟨fun h => (balanced_iff L w).mpr (fun j => ?_),fun h => enters_commutator L _ h⟩
  have he : (commutator (Kernel D)).map (restore 0) ≤ commutator (FreeGroup D) := by
    rw [commutator_def,commutator_def,Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact he ⟨_,h j,read_restore L w j⟩

variable {p : ℕ} [NeZero p] [AddGroup X] (R : J → X →+ ZMod p)

/-- The injection on abelianizations, expressed as an intersection. -/
def Injects : Prop :=
  ∀ g ∈ H R, (∀ j, g j ∈ ⁅N (ZMod p),N (ZMod p)⁆) → g ∈ ⁅H R,H R⁆

/-- Only the first n+1 layers of the ambient group are inspected.
A single correction in the derived row group must work on every column. -/
def Shallow (n : ℕ) : Prop :=
  ∀ g ∈ H R, (∀ j, g j ∈ ⁅N (ZMod p),N (ZMod p)⁆) →
    ∃ c ∈ ⁅H R,H R⁆, ∀ j, g j * c j ∈ lowerCentralSeries _ (n+1)

theorem shallow_iff [Finite J] {n : ℕ} (hc : Cover (inputs R) 0 n) :
    Shallow R n ↔ Injects R := by
  constructor
  · intro h g hg hn
    obtain ⟨c,hc',hm⟩ := h g hg hn
    have hz (j : J) : c j ∈ ⁅N (ZMod p),N (ZMod p)⁆ :=
      port_derived_le (fun x hx => at_kernel R x hx j) ∅ ⟨c,hc',rfl,by simp⟩
    exact (⁅H R,H R⁆.mul_mem_cancel_right hc').mp
      ((deep R hc (g*c) hm).2 (fun j => Subgroup.mul_mem _ (hn j) (hz j)))
  intro h g hg hn
  exact ⟨g⁻¹,Subgroup.inv_mem _ (h g hg hn),fun j => by simp⟩

theorem shallow_one : Shallow R 1 := by
  intro g _ hn
  exact ⟨1,Subgroup.one_mem _,fun j => by simpa using (derived_third p) (hn j)⟩

variable [Fintype X] [DecidableEq X] [Nonempty J]

theorem injects_iff : Injects R ↔ Lifts (inputs R) := by
  constructor
  · intro h
    exact lifts_of_corrections _ 0 (code (inputs R) u) (fun w => (read_iff _ w).mp)
      (fun w hw => h _ (readWord_mem _ w) ((kernel_iff _ w).mpr hw))
  rintro h _ ⟨w,rfl⟩ hn
  obtain ⟨v,hv,hc⟩ := h _ ((kernel_iff _ w).mp hn)
  rw [H,← corrections_eq_derived]
  refine ⟨w ++ opposite v,?_,?_⟩
  · rw [readWord_append,readWord_opposite,(read_iff _ v).mpr hv,inv_one,mul_one]
  rw [count_append,count_opposite,hc,add_neg_cancel]

theorem shallow_iff_lifts [Finite J] {n : ℕ} (hc : Cover (inputs R) 0 n) :
    Shallow R n ↔ Lifts (inputs R) :=
  (shallow_iff R hc).trans (injects_iff R)

theorem three_set_lifts [Finite J] (hc : Cover (inputs R) 0 1) : Lifts (inputs R) :=
  (shallow_iff_lifts R hc).mp (shallow_one R)

end OrderedPhases.Translation
