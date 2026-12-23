import Formalizations.UniversalNull.CodedHulls
import Formalizations.UniversalNull.SmallFamilies

/-! A single G-delta code produces a Borel set for the sigma-algebra
definition used by the original paper project. The trace of the
Borel set is exactly the part of the ambient hull in the model. -/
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

theoremₛ hull_is_borel {w P C F Q X : M.Domain}
    (fn : M.IsSetFunctionFromTo pairs F w Q)
    (op : ∀ S, ∃ Y, CantorMass.Open_d M w P Y ∧
      ∀ x, M.mem x P → (M.mem x Y ↔ ∃ W, M.mem W C ∧ M.mem W S ∧ M.mem x W))
    (k : ∀ x, M.mem x X ↔ M.mem x P ∧ ∀ n, M.mem n w →
      ∃ S, Entry_d M n S F ∧ ∃ W, M.mem W C ∧ M.mem W S ∧ M.mem x W) :
    Borel_d pairs w P X := by
  obtainₛ A,p := ⟪𝒫(P)⟫
  obtainₛ g,f,a := ⟪n ∈ w ↦ T ∈ A | ∀ x, x ∈ T ↔ x ∈ P ∧
    ¬ (∃ S, entry_sat_l(n,S,F) ∧ ∃ W ∈ C, W ∈ S ∧ x ∈ W)⟫ using pairs
  case total =>
    intro n _
    obtainₛ T,t := ⟪x ∈ P | ¬ (∃ S, entry_sat_l(n,S,F) ∧ ∃ W ∈ C, W ∈ S ∧ x ∈ W)⟫
    exact ⟨T,t⟩
  case unique =>
    intro n _ T R i j
    exact Z.1.eq_of_same_members _ _ fun x => (i x).trans (j x).symm
  case bound =>
    intro n T _ d
    exact (p _).mpr (fun x t => ((d x).mp t).1)
  obtainₛ R,r := ⟪ranₛ(g)⟫
  obtainₛ Y,u := ⟪⋃R⟫
  refine ⟨fun x h => ((k x).mp h).1,fun I b => ?_⟩
  refine b.2.1 Y (b.2.2 R ?_ (family_size Z f r) Y u) X ?_
  · intro T t
    obtain_dep ⟨n,e⟩ := (r _).mp t
    obtain ⟨j,d⟩ := (a _ _).mp e
    obtain_dep ⟨S,_,m⟩ := fn.2.2 _ j
    obtain_dep ⟨O,h,l⟩ := op S
    refine b.2.1 O (b.1 _ h) T fun x => (d x).trans ?_
    apply and_congr_right
    intro xp
    apply not_congr
    rw [l x xp]
    refine ⟨?_,fun z => ⟨S,m,z⟩⟩
    rintro ⟨S',m',z⟩
    exact (fn.1.2 _ _ _ m' m) ▸ z
  intro x
  rw [k]
  apply and_congr_right
  intro xp
  constructor
  · intro all h
    obtain_dep ⟨T,t,d⟩ := (u x).mp h
    obtain_dep ⟨n,e⟩ := (r _).mp t
    obtain ⟨j,z⟩ := (a _ _).mp e
    exact ((z x).mp d).2 (all n j)
  intro h n j
  obtain_dep ⟨T,_,e⟩ := f.2.2 _ j
  exact Classical.byContradiction fun m =>
    h ((u x).mpr ⟨T,(r _).mpr ⟨n,e⟩,(((a n T).mp e).2 x).mpr ⟨xp,m⟩⟩)

variable {V : StandardWorld.{u}} {H : Set Bits}

theorem StandardWorld.codedGdelta.borel (c : V.codedGdelta H) :
    ∃ X, Borel_d V.pairing V.w V.P X ∧ V.traceBits X = V.traceBits V.P ∩ H := by
  obtain ⟨X,s,e⟩ := c.internal
  obtain ⟨S,⟨F,Q,fn,a⟩,rfl⟩ := c
  refine ⟨X,hull_is_borel V.zfc (C := V.C) fn ?_ ?_,e⟩
  · intro T
    obtain ⟨Y,b,p⟩ := V.read_open T
    refine ⟨Y,b,fun i h => (p i h).symm.trans ?_⟩
    rw [V.open_mem]
    refine ⟨fun ⟨W,t,d⟩ => ⟨_,V.win_mem W,t,(V.win_trace h _).mp d⟩,?_⟩
    rintro ⟨W,m,t,d⟩
    obtain ⟨W,rfl⟩ := V.ordinary_window m
    exact ⟨W,t,(V.win_trace h _).mpr d⟩
  intro i
  constructor
  · intro m
    have p := s i m
    have t := (V.trace_mem p X).mpr m
    rw [e] at t
    refine ⟨p,fun j d => ?_⟩
    obtain ⟨n,rfl⟩ := V.ordinary_nat d
    obtain ⟨W,h,b⟩ := (V.open_mem _ _).mp (mem_iInter.mp t.2 n)
    exact ⟨S n,a n,_,V.win_mem W,h,(V.win_trace p _).mp b⟩
  rintro ⟨p,t⟩
  apply (V.trace_mem p X).mp
  rw [e]
  refine ⟨⟨i,p,p,rfl⟩,mem_iInter.mpr fun n => ?_⟩
  obtain ⟨R,b,W,d,g,u⟩ := t _ (V.check_mem n)
  have h := fn.1.2 _ _ _ b (a n)
  subst R
  obtain ⟨A,rfl⟩ := V.ordinary_window d
  exact (V.open_mem _ _).mpr ⟨A,g,(V.win_trace p A).mpr u⟩

variable (r : Ruler V)

include r in
theorem Ruler.borel_null {μ : Measure Bits} [IsFiniteMeasure μ] (m : V.hasMeasure μ)
    {X} (s : V.model.MemberSubset X V.P) :
    V.outer μ (V.traceBits X) = 0 ↔
      ∃ Y, V.model.MemberSubset X Y ∧ Borel_d V.pairing V.w V.P Y ∧
        V.outer μ (V.traceBits Y) = 0 := by
  constructor
  · intro h
    obtain ⟨H,c,k,b⟩ := (r.hull_iff m s).mp h
    obtain ⟨Y,t,e⟩ := c.borel
    refine ⟨Y,?_,t,bot_unique ((c.outer_le μ (X := V.traceBits Y) ?_).trans_eq b)⟩
    · intro i d
      apply (V.trace_mem (s i d) _).mp
      rw [e]
      exact ⟨⟨i,s i d,s i d,rfl⟩,k ⟨i,s i d,d,rfl⟩⟩
    rw [e]
    exact inter_subset_right
  rintro ⟨Y,d,_,b⟩
  refine bot_unique ((V.outer_mono μ (Y := V.traceBits Y) ?_).trans_eq b)
  rintro _ ⟨i,p,a,rfl⟩
  exact ⟨i,p,d i a,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
