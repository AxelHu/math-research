import ConditionalPowers.OriginalStarCentreRanks
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Filter Topology Metric TopologicalSpace
namespace ConditionalPowers.OriginalStarCover
/-- Any almost-everywhere local conclusion on a Borel open neighborhood of each point of a full set globalizes, even for a NONmeasurable final predicate. No measurable choice of neighborhoods is required. -/
theorem local_ae {Z:Type*} [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ:Measure Z) (S:Set Z) (full:∀ᵐ z ∂μ,z∈S) (P:Z→Prop) (local':∀ z∈S,∃ W,IsOpen W ∧ z∈W ∧ ∀ᵐ q ∂μ.restrict W,P q):
    ∀ᵐ q ∂μ,P q:=by
  classical
  choose! W op inside ae using local'
  obtain ⟨A,sub,count,cover⟩:=countable_cover_nhdsWithin (s:=S) (f:=W) (fun x hx=>mem_nhdsWithin_of_mem_nhds ((op x hx).mem_nhds (inside x hx)))
  letI:Countable A:=count.to_subtype
  have all:∀ᵐ z ∂μ,∀ i:A,z∈W i → P z:=ae_all_iff.mpr fun i=>(ae_restrict_iff' (op i (sub i.property)).measurableSet).mp (ae i (sub i.property))
  filter_upwards [all,full] with z h hz
  obtain ⟨a,st⟩:=mem_iUnion.mp (cover hz)
  obtain ⟨aA,zw⟩:=mem_iUnion.mp st
  exact h ⟨a,aA⟩ zw
variable {X Y:Type*} [NormedAddCommGroup X] [MetricSpace Y]
def separated {s:ℕ} (O:Set X) (G:X→Y) (T:Fin s→X→X):Set ((Fin s→X)×X):={q|q.2∈O ∧ ∀ i,T i (q.1 i)∈O ∧ G q.2≠G (T i (q.1 i))}
theorem opened {s:ℕ} (O:Set X) (op:IsOpen O) (G:X→Y) (g:ContinuousOn G O) (T:Fin s→X→X) (c:∀ i,Continuous (T i)):
    IsOpen (separated O G T):=by
  apply isOpen_iff_mem_nhds.mpr;intro z hz
  have cent:ContinuousAt (fun v:(Fin s→X)×X=>G v.2) z:=(g.continuousAt (op.mem_nhds hz.1)).comp continuousAt_snd
  have each i:∀ᶠ v:(Fin s→X)×X in 𝓝 z,T i (v.1 i)∈O ∧ G v.2≠G (T i (v.1 i)):=by
    have ct:Continuous (fun v:(Fin s→X)×X=>T i (v.1 i)):=(c i).comp ((continuous_apply i).comp continuous_fst)
    have hO:∀ᶠ v:(Fin s→X)×X in 𝓝 z,T i (v.1 i)∈O:=ct.continuousAt.tendsto (op.mem_nhds (hz.2 i).1)
    have gh : ContinuousAt G ((fun v:(Fin s→X)×X=>T i (v.1 i)) z) := g.continuousAt (op.mem_nhds (hz.2 i).1)
    have other : ContinuousAt (fun v:(Fin s→X)×X=>G (T i (v.1 i))) z := gh.comp (f:=fun v:(Fin s→X)×X=>T i (v.1 i)) ct.continuousAt
    have together:=cent.prodMk other
    have avoid:∀ᶠ v:(Fin s→X)×X in 𝓝 z,G v.2≠G (T i (v.1 i)):=together.tendsto (isClosed_diagonal.isOpen_compl.mem_nhds (hz.2 i).2)
    exact hO.and avoid
  have hO:∀ᶠ v:(Fin s→X)×X in 𝓝 z,v.2∈O:=continuousAt_snd.tendsto (op.mem_nhds hz.1)
  exact hO.and (eventually_all.mpr each)
omit [MetricSpace Y] in
theorem boxes {s:ℕ} (O:Set X) (G:X→Y) (T:Fin s→X→X) (op:IsOpen (separated O G T)) (q) (hq:q∈separated O G T):
    ∃ r:ℝ,0<r ∧ ball q.2 r⊆O ∧ (∀ i,T i '' ball (q.1 i) r ⊆ O) ∧ ∀ x∈ball q.2 r,∀ i z,z∈ball (q.1 i) r → G x≠G (T i z):=by
  classical
  obtain ⟨r,hr,inside⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds hq)
  have all (a:Fin s→X) (x:X) (h:∀ i,a i∈ball (q.1 i) r) (h':x∈ball q.2 r):(a,x)∈separated O G T:=by
    apply inside
    rw [←ball_prod_same q.1 q.2,ball_pi q.1 hr]
    exact ⟨fun i _=>h i,h'⟩
  have upd (i:Fin s) (z:X) (h:z∈ball (q.1 i) r):∀ j,update q.1 i z j∈ball (q.1 j) r:=by
    intro j;by_cases e:j=i
    · subst j;simpa using h
    · simpa [update_of_ne e] using (show q.1 j∈ball (q.1 j) r from mem_ball_self hr)
  refine ⟨r,hr,(fun x hx=>(all q.1 x (fun _=>mem_ball_self hr) hx).1),?_,?_⟩
  · rintro i _ ⟨z,hz,rfl⟩;simpa using ((all _ q.2 (upd i z hz) (mem_ball_self hr)).2 i).1
  · intro x hx i z hz;simpa using ((all _ x (upd i z hz) hx).2 i).2
#print axioms local_ae
#print axioms boxes
end ConditionalPowers.OriginalStarCover
