import Formalizations.UniversalNull.SmallTraceWindow

/-! Property (S) for arbitrary subsets of the Cantor space.
Both size bounds are internal. The stronger intersection lemma
also permits each member of the second family to be universally null. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing


variable (V : StandardWorld.{u}) {I K H F X Y t κ δ : V.model.Domain}

theorem StandardWorld.empty_outer (μ : Measure Bits)
    (h : ∀ x, ¬ V.model.mem x X) : V.outer μ (V.traceBits X) = 0 := by
  have l : V.traceBits X ⊆ V.traceBits (V.win ⊥) := by
    rintro _ ⟨x,_,a,_⟩
    exact (h x a).elim
  apply nonpos_iff_eq_zero.mp
  apply (V.outer_mono μ l).trans
  rw [V.window_mass]
  change μ ∅ ≤ 0
  rw [measure_empty]

theorem StandardWorld.scatter_test (s : V.atMost H I) (u : V.model.IsUnionOf X H)
    (p : V.model.Domain → Prop)
    (empty : ∀ Z, (∀ x, ¬ V.model.mem x Z) → p Z)
    (each : ∀ Z, V.model.mem Z H → V.model.MemberSubset Z V.P ∧ p Z) :
    ∃ L, TotalSet_d V.model V.P I L X ∧
      ∀ i, V.model.mem i I → ∀ Z, FiberSet_d V.model V.P L i Z → p Z := by
  obtain ⟨L,a,b⟩ := scatter_family V.zfc s V.P
  have sub : V.model.MemberSubset X V.P := by
    intro x m
    obtain ⟨Z,k,h⟩ := (u _).mp m
    exact (each _ k).1 x h
  refine ⟨L,b _ u sub,fun i k Z d => ?_⟩
  rcases a i Z k d with e|⟨W,n,g⟩
  · exact empty _ e
  have eq : Z = W := V.extensional.eq_of_same_members _ _ fun x =>
    (g x).trans ⟨And.right,fun h => ⟨(each _ n).1 x h,h⟩⟩
  exact eq.symm ▸ (each _ n).2

def StandardWorld.smallTrace (κ δ : V.model.Domain) : Prop :=
  ∀ F, V.atMost F κ →
    (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.outer cantorHaar (V.traceBits X) = 0) →
    ∀ Y, V.model.MemberSubset Y V.P → V.atMost Y δ → V.traceBits Y ⊆ V.unionOf F →
      V.outer cantorHaar (V.traceBits Y) = 0

variable {V} (r : Ruler V)

theorem Ruler.slice_test (d : r.cuts t = lawCuts cantorHaar)
    (test : SliceTest_d (M := V.model) V.w V.P V.C V.E r.D r.L r.A r.z r.o r.d t I K)
    (sf : V.atMost F I)
    (a : ∀ Z, V.model.mem Z F → V.model.MemberSubset Z V.P ∧ V.outer cantorHaar (V.traceBits Z) = 0)
    (sh : V.atMost H K) (b : ∀ Z, V.model.mem Z H → Laws.OuterZero_d V.pairing V.w V.P Z)
    (x : V.model.IsUnionOf X F) (y : V.model.IsUnionOf Y H) {Z : V.model.Domain}
    (z : ∀ i, V.model.mem i Z ↔ V.model.mem i X ∧ V.model.mem i Y) :
    V.outer cantorHaar (V.traceBits Z) = 0 := by
  obtain ⟨L,l,e⟩ := V.scatter_test sf x (fun T => V.outer cantorHaar (V.traceBits T) = 0)
    (fun _ => V.empty_outer _) a
  obtain ⟨M,m,k⟩ := V.scatter_test sh y (fun T => V.nullForAll (V.traceBits T))
    (fun _ h μ _ _ _ => V.empty_outer μ h) (fun T j => (r.outerZero_iff T).mp (b T j))
  refine ((r.outer_iff d Z).mp (test L M ?_ ?_ X Y Z l m z)).2
  · intro i g T h
    exact (r.outer_iff d T).mpr ⟨fun u s => ((h u).mp s).1,e i g T h⟩
  intro i g T h
  apply (r.universal_iff T).mpr
  rw [r.universal_eq]
  exact ⟨fun u s => ((h u).mp s).1,k i g T h⟩

theorem Ruler.slice_singletons (d : r.cuts t = lawCuts cantorHaar)
    (test : SliceTest_d (M := V.model) V.w V.P V.C V.E r.D r.L r.A r.z r.o r.d t I K)
    (a : V.atMost κ I) (b : V.atMost δ K) : V.smallTrace κ δ := by
  intro F s n Y p m l
  obtain ⟨X,x⟩ := KP.exists_union V.kp F
  obtain ⟨H,j,y,k⟩ := singleton_range V.zfc Y
  refine r.slice_test d test (CantorMass.trans V.zfc s a) n
    (CantorMass.trans V.zfc j (CantorMass.trans V.zfc m b)) ?_ x y ?_
  · intro Z h
    obtain ⟨i,t,g⟩ := k Z h
    exact (r.outerZero_iff Z).mpr ⟨fun w q => ((g w).mp q).symm ▸ p i t,V.singleton_null (p i t) g⟩
  rw [← V.trace_union x] at l
  exact fun i => ⟨fun h => ⟨(V.trace_mem (p i h) X).mp (l ((V.trace_mem (p i h) Y).mpr h)),h⟩,
    And.right⟩

theorem StandardWorld.read_slice (V : StandardWorld.{u}) {κ δ}
    (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (two : V.model.IsHartogsNumber V.pairing δ κ)
    (h : V.model.SatisfiesSentence sliceWindow) : V.smallTrace κ δ := by
  rw [Structure.satisfiesSentence_iff] at h
  let ρ := Definable.nilEnv V.w
  obtain ⟨w,P,C,E,D,L,A,z,o,d,t,I,F,K,⟨win,g,p,f,b,_⟩,big,test⟩ :=
    (sliceWindow_sat_l V.pairing V.extensional ρ).mp (h ρ.free)
  have e := V.only_omega win.1
  subst w
  have space : P = V.P := V.extensional.eq_of_same_members _ _ fun i =>
    (win.2.1 i).trans (V.windows.2.1 i).symm
  subst P
  have empty : E = V.E := V.extensional.eq_of_empty_l win.2.2.1 V.windows.2.2.1
  subst E
  have book : C = V.C := V.extensional.eq_of_same_members _ _ fun i =>
    ⟨window_transfer V.zfc V.standard win V.windows i,
      window_transfer V.zfc V.standard V.windows win i⟩
  subst C
  let r : Ruler V := ⟨D,L,A,z,o,d,g⟩
  obtain ⟨N,J,l⟩ := collect_ideals V.zfc V.w V.P V.C V.E D L A z o d t
  obtain ⟨H,sz,k⟩ := ordinary_internal_bad V.zfc l b
  have y := (fair_cuts_iff _).mp ⟨(r.probability_test t).mp p,(r.fair_test t).mp f⟩
  have ki : V.atMost κ I := by
    apply V.above_hartogs one
    intro small
    have bad := (r.represented y l).1.breaks_iff.mp k
    obtain ⟨X,hx⟩ := KP.exists_union V.kp H
    apply bad.2
    rw [← V.trace_union hx]
    exact ((V.library_null X).mp (CantorMass.countable_union V.zfc V.windows.1 V.windows.2.1
      (CantorMass.trans V.zfc sz small) (fun Y m => (V.library_null _).mpr (bad.1 Y m))
      (fun x => (hx x).mp))).2
  exact r.slice_singletons y test ki (V.above_hartogs two fun v => big (CantorMass.trans V.zfc v ki))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
