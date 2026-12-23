import Formalizations.UniversalNull.LibraryConclusion
import CantorUnion

/-! The Haar minimum is at least the first uncountable cardinal.
Every set smaller than the universal minimum is universally null.
All size bounds are internal injections. -/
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

variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "pairs" => kpair_interpretation_l M (And.left Z)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))

theoremₛ singleton_range (X : M.Domain) :
    ∃ I, M.CardinalLessOrEqual pairs I X ∧ M.IsUnionOf X I ∧
      ∀ Y, M.mem Y I → ∃ x, M.mem x X ∧ ∀ y, M.mem y Y ↔ y = x := by
  obtainₛ Q,pq := ⟪𝒫(X)⟫
  obtainₛ f,fn,read := ⟪x ∈ X ↦ Y ∈ Q | ∀ y, y ∈ Y ↔ y = x⟫ using pairs
  case total =>
    intro x _
    obtainₛ A,h := ⟪{x}⟫
    exact ⟨A,h⟩
  case unique =>
    intro x _ A B a b
    exact Z.1.eq_of_same_members _ _ fun y => (a y).trans (b y).symm
  case bound =>
    intro x Y m g
    exact (pq _).mpr (fun y d => ((g y).mp d).symm ▸ m)
  obtainₛ I,ran := ⟪ranₛ(f)⟫
  have single Y (m : M.mem Y I) := (exists_congr fun x => read x Y).mp ((ran Y).mp m)
  refine ⟨I,family_size Z fn ran,?_,single⟩
  intro x
  constructor
  · intro a
    obtain_dep ⟨Y,_,b⟩ := fn.2.2 _ a
    exact ⟨Y,(ran _).mpr ⟨x,b⟩,(((read x Y).mp b).2 _).mpr rfl⟩
  rintro ⟨Y,m,b⟩
  obtain_dep ⟨i,g,h⟩ := single Y m
  exact ((h x).mp b).symm ▸ g

variable (V : StandardWorld.{u})

theorem StandardWorld.outer_mono (μ : Measure Bits) {X Y} (s : X ⊆ Y) :
    V.outer μ X ≤ V.outer μ Y := by
  exact le_iInf fun O => V.outer_le μ O.property.1 (s.trans O.property.2)

theorem StandardWorld.singleton_null {Y x} (p : V.model.mem x V.P)
    (a : ∀ i, V.model.mem i Y ↔ i = x) : V.nullForAll (V.traceBits Y) := by
  intro μ o m _
  by_contra e
  obtain ⟨j,g⟩ := small_budget (pos_iff_ne_zero.mpr e)
  obtain ⟨k,d⟩ := narrow_diffuse.mp m j
  let W := prefixCell k (V.read x)
  have h : V.traceBits Y ⊆ V.traceBits (V.win W) := by
    rintro _ ⟨i,_,b,rfl⟩
    obtain rfl := (a i).mp b
    exact (V.trace_mem p _).mpr ((V.win_trace p W).mp
      (mem_prefixCell.mpr fun _ _ => rfl))
  exact g.not_ge ((V.outer_mono μ h).trans ((V.window_mass μ W).le.trans
    (d W (prefixCell_narrow k _))))

theorem StandardWorld.small_null {b i X} (hi : V.addsAt V.nullForAll b)
    (l : V.model.mem i b) (s : V.model.MemberSubset X V.P) (a : V.atMost X i) :
    V.nullForAll (V.traceBits X) := by
  obtain ⟨F,size,g,k⟩ := singleton_range V.zfc X
  rw [V.trace_union g]
  apply hi.closure l (CantorMass.trans V.zfc size a)
  intro Y m
  obtain ⟨x,p,h⟩ := k Y m
  exact ⟨fun y d => ((h y).mp d).symm ▸ s x p,V.singleton_null (s x p) h⟩

theorem StandardWorld.haar_uncountable {a} (lo : V.addsAt V.haarNull a) :
    ¬ V.atMost a V.w := by
  intro size
  obtain ⟨F,d,h⟩ := ((V.library_add _).mpr lo).2.1
  obtain ⟨X,g⟩ := KP.exists_union V.kp F
  exact (CantorMass.union_iff V.zfc h.1 g).mp h
    (CantorMass.countable_union V.zfc V.windows.1 V.windows.2.1
      (CantorMass.trans V.zfc d size) h.1 (fun i => (g i).mp))

theorem StandardWorld.aleph_one_le {κ a} (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (lo : V.addsAt V.haarNull a) : V.model.MemberSubset κ a := by
  rcases KP.ordinal_trichotomy_l V.kp one.1 lo.1.1 with e|h|h
  · exact e ▸ fun _ k => k
  · exact lo.1.1.transitive.memberSubset h
  exact (V.haar_uncountable lo ((one.2 _ lo.1.1).mp h)).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
