import CutOverlaps.BorderGeometry
import CutOverlaps.BorderMoments
import CutOverlaps.BorderRecordTails

/-! A version of the cut density with simultaneous moment bounds and conditional past laws. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ}
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}
variable {T : Type*} [MeasurableSpace T] {p : Law T} {δ : ℝ} {Φ : ℝ → ℝ}

def pastLaw (p : Law T) (D : Stream T × Stream T → ℝ) (y : Stream T) :=
  p.pair.fst.withDensity (fun x => ENNReal.ofReal (D (x,y)))

structure SectionBounds (p : Law T) (m J : ℕ) (δ : ℝ) (Φ : ℝ → ℝ)
    (D : Stream T × Stream T → ℝ) : Prop where
  measurable : Measurable D
  nonnegative : ∀ z, 0 ≤ D z
  density : p.pair = (p.pair.fst.prod p.pair.snd).withDensity (fun z => ENNReal.ofReal (D z))
  original : (fun z => D (past z,future z)) =ᵐ[joint p.μ 0] Touch.h p
  normalized : ∀ y, IsProbabilityMeasure (pastLaw p D y)
  square : ∃ c : ℝ, c < m+δ ∧ ∀ y, AtMost p.pair.fst (fun x => D (x,y)^2) c
  young : ∃ c : ℝ, c < Φ m/m+δ ∧ ∀ y, AtMost p.pair.fst (fun x => Φ (D (x,y))) c
  powers : ∀ u : ℝ, 1 ≤ u → ∃ c : ℝ, ∀ y, AtMost p.pair.fst (fun x => D (x,y)^u) c
  simultaneous : ∃ Y : Set (Stream T), (∀ᵐ y ∂p.pair.snd, y ∈ Y) ∧
    ∀ F : Finset (Stream T), (∀ y ∈ F, y ∈ Y) → ∀ s : ℕ, (∀ y ∈ F, p.right y = s) →
      ∃ ν : Measure (Stream T), (∀ y ∈ F, ν ≤ pastLaw p D y) ∧
        ν univ ≤ 1 ∧ 0 < ν univ ∧ (F.card ≤ J → 1-δ < ν.real univ)

theorem original_density {D : Stream T × Stream T → ℝ}
    (md : Measurable D) (nn : ∀ z, 0 ≤ D z)
    (e : p.pair = (p.pair.fst.prod p.pair.snd).withDensity (fun z => ENNReal.ofReal (D z))) :
    (fun z => D (past z,future z)) =ᵐ[joint p.μ 0] Touch.h p := by
  let u : Path T ≃ᵐ Stream T × Stream T :=
    ⟨⟨CommonStates.Process.cut 0,sew,sew_cut,cut_sew⟩,CommonStates.Process.m_cut 0,sew_m⟩
  have emb : MeasurableEmbedding (CommonStates.Process.cut (Λ := T) 0) := u.measurableEmbedding
  have a := emb.rnDeriv_map p.μ (joint p.μ 0)
  rw [Touch.split] at a
  let Q := p.pair.fst.prod p.pair.snd
  have v : (fun z => ENNReal.ofReal (D z)) =ᵐ[Q] p.pair.rnDeriv Q :=
    (withDensity_eq_iff_of_sigmaFinite md.ennreal_ofReal.aemeasurable
      (p.pair.measurable_rnDeriv _).aemeasurable).mp
      (e.symm.trans (p.pair.withDensity_rnDeriv_eq Q p.domination).symm)
  have mp : MeasurePreserving (CommonStates.Process.cut 0) (joint p.μ 0) Q :=
    ⟨CommonStates.Process.m_cut _,Touch.split p⟩
  filter_upwards [a,mp.quasiMeasurePreserving.ae v] with z hz he
  exact (ENNReal.toReal_ofReal (nn _)).symm.trans (congrArg ENNReal.toReal (he.trans hz))

end CutOverlaps.History.Junction.Border
end

/-! All bounds use one version of the cut density and one common set of futures. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {Φ : ℝ → ℝ} {o : Data m k B N J ε ε χ (envelope m Φ)} {d : Readers o.P m k B}
    {δ : ℝ}

theorem Reads.report (h : Reads o d) (hΦ : FiniteYoung Φ)
    (settings : Record.Settings N J ε ε χ (envelope m Φ))
    (le : ε ≤ 1) (close : ε ≤ δ)
    (second : m*(1+ε)+ε < m+δ)
    (other : (Φ m + ε * Φ (2*m))/m + ε < Φ m/m+δ) :
    SectionBounds h.law m J δ Φ (likelihood o d) := by
  refine ⟨likelihood_m o d,likelihood_pos _ _,h.density,
    original_density (p := h.law) (likelihood_m _ _) (likelihood_pos _ _) h.density,
    h.probability,⟨_,second,h.square hΦ settings⟩,⟨_,other,h.young hΦ settings le⟩,
    h.powers settings,?_⟩
  obtain ⟨f,fac⟩ := h.projection
  refine ⟨{y | d.right y = f (h.law.right y)},fac,?_⟩
  intro F good s hs
  have eq : ∀ y ∈ F, d.right y = f s := fun y hy =>
    Eq.trans (good y hy) (congrArg f (hs y hy))
  obtain ⟨ν,dom,small,pos,paid⟩ := h.common F _ eq
  exact ⟨ν,dom,small,pos,fun bound => (sub_le_sub_left close 1).trans_lt (paid bound)⟩

end CutOverlaps.History.Junction.Border
end

/-! Attainment at the integer boundary with all finite conditional moments. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ}
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

/-- The positive half of the integer-boundary theorem. The contraction
is a single rational number. The same process works at every finite
moment order and for every finite family of futures in the conclusion. -/
theorem attain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : Module.finrank ℝ E = m*k+1)
    {Φ : ℝ → ℝ} (hΦ : FiniteYoung Φ) {δ : ℝ} (hδ : 0 < δ) (hj : 1 ≤ J) :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : Fintype T) (_ : Nonempty T)
      (_ : MeasurableSingletonClass T) (g : SimInput T E) (p : Law T),
      Function.Injective g.f ∧ Cost.Spans g ∧ Cost.Full p ∧
      (∃ a b : ℕ, 0 < a ∧ a < b ∧ ∀ x, g.r x = (a:ℝ) / b) ∧
      (p.active.Finite ∧ p.active.ncard = m) ∧
      Cost.B p g.system = Module.finrank ℝ E ∧ Cost.actual p g.system = (k:ℝ)+1 ∧
      g.system.Conclusion p ∧ ∃ D, SectionBounds p m J δ Φ D := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero k := ⟨by omega⟩
  obtain ⟨t,ht,small,close,second,other⟩ := margins hΦ (by exact_mod_cast hm : 1 ≤ (m:ℝ)) hδ
  obtain ⟨n,n5,nn,few,high⟩ := alphabet_size ht small hj
  obtain ⟨b,a,nb,scale⟩ := choose m k n n5
  haveI : NeZero b := nb
  have settings : Record.Settings n J t t (exponent b a) (envelope m Φ) :=
    ⟨ht,ht,hj,n5,nn,few,scale.low,scale.high,hΦ.envelope_mono (Nat.cast_nonneg _),
      fun _ lt => hΦ.growth (Nat.cast_nonneg _) lt⟩
  obtain ⟨o⟩ := Record.build (none : R m k b) settings
  obtain ⟨d,h⟩ := decoding o high
  obtain ⟨g,inj,span,full,ratio,best,dim⟩ := geometry E hd scale o high h.preserves h.count
  refine ⟨A m k b o.P,inferInstance,inferInstance,inferInstance,inferInstance,g,h.law,inj,span,
    full,⟨a,b+1,scale.alpha,scale.less,?_⟩,h.count,best,dim,g.compatible h.law,
    likelihood o d,h.report hΦ settings (by linarith) close.le second other⟩
  intro x
  simpa only [Nat.cast_add,Nat.cast_one] using ratio x

end CutOverlaps.History.Junction.Border
end
