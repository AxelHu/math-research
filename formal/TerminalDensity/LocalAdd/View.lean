import TerminalDensity.LocalAdd.Levels

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

namespace Samples
variable (s : Samples)

/-- The same subsequence is used for both unthresholded laws, all
thresholds and all layers. The rank comparison is not part of this
structure. -/
structure View where
  seq : ℕ → ℕ
  inc : StrictMono seq
  M : ℝ → ℝ
  X : ℝ → ℝ
  A : ℕ → ℕ → ℝ → ℝ
  B : ℕ → ℝ → ℝ
  hm : Profile M
  hx : Profile X
  ha : ∀ i k, Profile (A i k)
  hb : ∀ i, Profile (B i)
  ctr : ∀ x, Tendsto (fun n => prim (s.active (seq n)) x) atTop (𝓝 (prim M x))
  sp : ∀ x, Tendsto (fun n => prim (s.space (seq n)) x) atTop (𝓝 (prim X x))
  ini : ∀ i k x, Tendsto (fun n => prim (s.pre i k (seq n)) x) atTop (𝓝 (prim (A i k) x))
  fin : ∀ i x, Tendsto (fun n => prim (s.post i (seq n)) x) atTop (𝓝 (prim (B i) x))

def family : (Bool ⊕ (ℕ × ℕ)) → ℕ → ℝ → ℝ
  | .inl false => s.active
  | .inl true => s.space
  | .inr (i,0) => s.post i
  | .inr (i,k+1) => s.pre i k

theorem family_profile (r : Bool ⊕ (ℕ × ℕ)) (n : ℕ) :
    Profile (s.family r n) := by
  rcases r with (r | ⟨i,k⟩)
  · cases r
    · exact arrayActive_profile _ (s.activity n)
    · exact arrayActive_profile _ (s.scale n)
  cases k
  · exact arrayOut_profile _ _ _ _
  · exact arrayIn_profile _ _ _ _

theorem view_exists : Nonempty (View s) := by
  obtain ⟨σ,f,hi,hf,ht⟩ := profile_subsequence_all s.family_profile
  exact ⟨⟨σ,hi,f (.inl false),f (.inl true),fun i k => f (.inr (i,k+1)),
    fun i => f (.inr (i,0)),hf (.inl false),hf (.inl true),fun i k => hf (.inr (i,k+1)),
    fun i => hf (.inr (i,0)),ht (.inl false),ht (.inl true),
    fun i k => ht (.inr (i,k+1)),fun i => ht (.inr (i,0))⟩⟩

namespace View
variable {s} (v : View s)

theorem pre_track (i k : ℕ) : Track (fun n => s.pre i k (v.seq n)) (v.A i k) :=
  Track.profiles (fun _ => arrayIn_profile _ _ _ _) (v.ha i k) (v.ini i k)

theorem post_track (i : ℕ) : Track (fun n => s.post i (v.seq n)) (v.B i) :=
  Track.profiles (fun _ => arrayOut_profile _ _ _ _) (v.hb i) (v.fin i)

theorem activity_track : Track (fun n => s.active (v.seq n)) v.M :=
  Track.profiles (fun n => arrayActive_profile _ (s.activity (v.seq n))) v.hm v.ctr

theorem spatial_track : Track (fun n => s.space (v.seq n)) v.X :=
  Track.profiles (fun n => arrayActive_profile _ (s.scale (v.seq n))) v.hx v.sp

theorem no_late : ∀ᵐ y : ℝ, 1 ≤ y → v.M y = 0 := by
  let u (x : ℝ) : ℝ := if x < 1 then 1 else 0
  have hu : Profile u := by
    refine ⟨measurable_const.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const,?_,?_⟩
    all_goals intro x; unfold u; split <;> norm_num
  have hc : Track (fun _ => u) u :=
    Track.profiles (fun _ => hu) hu (fun _ => tendsto_const_nhds)
  have hb : ∀ n x, s.active (v.seq n) x ≤ u x := by
    intro n x
    unfold u
    split
    · exact (s.activity _ _).2
    rename_i hx
    have hh : s.N (v.seq n) ≤ ⌊(s.N (v.seq n) : ℝ)*x⌋₊ :=
      Nat.le_floor (le_mul_of_one_le_right (by positivity) (le_of_not_gt hx))
    exact (s.stop _ _ hh).le
  filter_upwards [v.activity_track.mono hc hb] with y hy
  intro hl
  have hu' : u y = 0 := if_neg (not_lt.mpr hl)
  exact le_antisymm (hy.trans_eq hu') (v.hm.nn y)

theorem incoming_approx (i k : ℕ) : Nonempty (Approximation (v.A i k) (v.B i) v.M) :=
  ⟨arrayApproximation (N := s.N ∘ v.seq) (p := s.p) (i := i)
    (α := s.α ∘ v.seq) (R := s.R ∘ v.seq) (E := s.E ∘ v.seq)
    (s.grow.comp v.inc.tendsto_atTop) (cut_pos k) (fun n => s.activity (v.seq n))
    (s.error.comp v.inc.tendsto_atTop) (s.smooth.comp v.inc.tendsto_atTop)
    (fun x _ => v.ini i k x) (fun x _ => v.fin i x) (fun x _ => v.ctr x)⟩

end View
end Samples

end TerminalDensity.LocalAdd
