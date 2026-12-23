import CutOverlaps.HistorySetsScale

/-! The monoid of products. Distinct lengths may meet, and the
identity need not be assigned a positive length. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] (F : OpenFamily Ω f)

def words : Submonoid (Function.End Ω) where
  carrier := {a | ∃ n, a ∈ level F n}
  one_mem' := ⟨0,one_mem F⟩
  mul_mem' := by
    rintro a b ⟨m,ha⟩ ⟨n,hb⟩
    refine ⟨m+n,?_⟩
    rw [level_add]
    exact Finset.mul_mem_mul ha hb

abbrev Element := ↥(words F)

def pack (a : ↥(level F n)) : Element F := ⟨a.val,n,a.property⟩

def stage (n : ℕ) : Finset (Element F) :=
  (level F n).attach.image (pack F)

theorem mem_stage {u : Element F} : u ∈ stage F n ↔ u.val ∈ level F n := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact a.property
  intro h
  exact Finset.mem_image.mpr ⟨⟨u.val,h⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem stage_nonempty [Nonempty A] (n : ℕ) : (stage F n).Nonempty := by
  obtain ⟨a,ha⟩ := level_nonempty F n
  exact ⟨pack F ⟨a,ha⟩,(mem_stage F).mpr ha⟩

theorem stage_image (n : ℕ) : (stage F n).image Subtype.val = level F n := by
  ext a
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact (mem_stage F).mp hu
  intro ha
  exact Finset.mem_image.mpr ⟨pack F ⟨a,ha⟩,(mem_stage F).mpr ha,rfl⟩

theorem stage_zero : stage F 0 = 1 := by
  ext u
  rw [mem_stage,level,pow_zero,Finset.mem_one,Finset.mem_one]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem stage_add (m n : ℕ) : stage F (m+n) = stage F m * stage F n := by
  ext u
  rw [mem_stage,level_add,Finset.mem_mul,Finset.mem_mul]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨pack F ⟨a,ha⟩,(mem_stage F).mpr ha,pack F ⟨b,hb⟩,
      (mem_stage F).mpr hb,Subtype.ext h⟩
  rintro ⟨a,ha,b,hb,rfl⟩
  exact ⟨_,(mem_stage F).mp ha,_,(mem_stage F).mp hb,rfl⟩

theorem stage_pow (m n : ℕ) : (stage F m)^n = stage F (m*n) := by
  induction n with
  | zero => rw [pow_zero,Nat.mul_zero,stage_zero]
  | succ n ih => rw [pow_succ,ih,Nat.mul_succ,stage_add]

end CutOverlaps.History.Sets
