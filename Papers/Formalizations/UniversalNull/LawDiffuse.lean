import Formalizations.UniversalNull.LawAgreement
import Formalizations.UniversalNull.BorelHulls

/-! The absence of atoms also holds outside the countable trace.
Compactness inside the model promotes pointwise small neighbourhoods
of its reals to covers of the ambient Cantor space. -/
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

theoremₛ collect_cheap {M : Structure.{u}} (Z : M.Models ZFC) (C t q : M.Domain) :
    ∃ S, ∀ W, M.mem W S ↔ M.mem W C ∧ EdgeRel_d M t W q := by
  obtainₛ S,k := ⟪W ∈ C | edgeRel_sat_l(t,W,q)⟫
  exact ⟨S,k⟩

variable {V : StandardWorld.{u}} {L : V.model.Domain}
    {μ : Measure Bits} [IsProbabilityMeasure μ]

theorem StandardWorld.closed_point (V : StandardWorld.{u}) {i} (p : V.model.mem i V.P) :
    ∃ X, Borel_d V.pairing V.w V.P X ∧ ∀ j, V.model.mem j X ↔ j = i := by
  obtain ⟨X,e⟩ := V.finite_set (fun _ : Unit => i)
  have t (j) : V.model.mem j X ↔ j = i := by simp [e]
  obtain ⟨Y,d⟩ := price_relative_compl V.zfc V.P X
  have o : CantorMass.Open_d V.model V.w V.P Y := by
    refine ⟨fun j h => ((d j).mp h).1,fun j h => ?_⟩
    obtain ⟨m,k⟩ := (d j).mp h
    have b : V.read j ≠ V.read i := fun a => k ((t _).mpr (V.read_inj m p a))
    obtain ⟨n,r⟩ := Function.ne_iff.mp b
    refine ⟨_,V.check_mem (n+1),fun y u v => (d y).mpr ⟨u,fun f => ?_⟩⟩
    obtain rfl := (t _).mp f
    exact r (congrFun ((V.agree_iff _ _ _).mp v) ⟨n,n.lt_succ_self⟩)
  refine ⟨X,Laws.borel_comp V.zfc (Laws.borel_open V.zfc o) ?_,t⟩
  intro j
  rw [d,t]
  exact ⟨fun h => ⟨h.symm ▸ p,fun k => k.2 h⟩,fun h =>
    Classical.byContradiction fun k => h.2 ⟨h.1,k⟩⟩

theorem StandardWorld.agrees.diffuse (a : V.agrees μ L) (l : Laws.Law_d V.pairing V.w V.P L)
    (r : Ruler V) (m : V.hasMeasure μ) : NoAtoms μ := by
  obtain ⟨t,e⟩ := (r.coded_iff μ).mpr m
  haveI : NullSingletonClass μ := by
    constructor
    intro x
    by_contra pos
    obtain ⟨j,h⟩ := small_budget (pos_iff_ne_zero.mpr pos)
    obtain ⟨S,k⟩ := collect_cheap V.zfc V.C t (r.num (precision j))
    have q (W : Window) : W ∈ V.traceRow S ↔ μ (W : Set Bits) ≤ budget j := by
      refine (k _).trans ((and_iff_right (V.win_mem W)).trans ?_)
      change r.cuts t W (precision j) ↔ _
      rw [e,lawCuts_precision]
    have cover : (↑(⊤ : Window) : Set Bits) ⊆ V.openRow S := by
      apply V.compact_cover
      rw [V.full_window]
      intro i p
      obtain ⟨X,b,d⟩ := V.closed_point p
      obtain ⟨u,v⟩ := l.1 _ b
      have z := Laws.diffuse V.zfc l v (fun x f y g => ((d x).mp f).trans ((d y).mp g).symm)
      have n := ((a.zero l X).mp ⟨u,v,z⟩).2
      obtain ⟨_,⟨R,_,rfl⟩,sub,c⟩ := (V.outer_zero μ _).mp n j
      obtain ⟨W,w,d'⟩ := (V.open_mem R _).mp (sub ⟨i,p,(d _).mpr rfl,rfl⟩)
      have s : (W : Set Bits) ⊆ V.openRow R :=
        fun y g => (V.open_mem R y).mpr ⟨W,w,g⟩
      exact (V.open_mem _ _).mpr ⟨W,(q W).mpr ((measure_mono s).trans c),d'⟩
    obtain ⟨W,w,d⟩ := (V.open_mem S x).mp (cover trivial)
    exact h.not_ge ((measure_mono (singleton_subset_iff.mpr d)).trans ((q W).mp w))
  exact Transport.atomless_of_null_singletons μ

theorem StandardWorld.agrees.unique {ν : Measure Bits} [IsProbabilityMeasure ν]
    (a : V.agrees μ L) (b : V.agrees ν L) (l : Laws.Law_d V.pairing V.w V.P L) :
    μ = ν := by
  apply lawCuts_unique
  funext W q
  obtain ⟨R,k⟩ := l.1 _ (V.borel_window W)
  obtain ⟨x,h⟩ := a _ _ k
  obtain ⟨y,g⟩ := b _ _ k
  have eq : V.price μ (V.win W) = V.price ν (V.win W) := h.symm.trans g
  rw [V.price_window,V.price_window] at eq
  change (μ.real (W : Set Bits) ≤ (q:ℝ)) = (ν.real (W : Set Bits) ≤ (q:ℝ))
  rw [eq]

variable (r : Ruler V)
include r

theorem Ruler.read_borel_law (l : Laws.Law_d V.pairing V.w V.P L) :
    ∃ μ : Measure Bits, IsProbabilityMeasure μ ∧ NoAtoms μ ∧ V.hasMeasure μ ∧ V.agrees μ L := by
  obtain ⟨v⟩ := read_law l
  obtain ⟨ν,o,p⟩ := v.probability
  have m := (r.coded_iff ν).mp (v.coded r p)
  have g := v.agreement r p
  exact ⟨ν,o,g.diffuse l r m,m,g⟩

theorem Ruler.unique_borel_law (l : Laws.Law_d V.pairing V.w V.P L) :
    ∃! ν : Measure Bits, IsProbabilityMeasure ν ∧ V.agrees ν L := by
  obtain ⟨ν,h,_,_,a⟩ := r.read_borel_law l
  refine ⟨ν,⟨h,a⟩,?_⟩
  rintro ξ ⟨k,b⟩
  exact b.unique a l

theorem Ruler.law_equivalence :
    (NoAtoms μ ∧ V.hasMeasure μ) ↔
      ∃ L, Laws.Law_d V.pairing V.w V.P L ∧ V.agrees μ L := by
  constructor
  · rintro ⟨a,m⟩
    exact r.write_borel_law m
  rintro ⟨L,l,g⟩
  obtain ⟨ν,b,a,m,h⟩ := r.read_borel_law l
  obtain rfl := h.unique g l
  exact ⟨a,m⟩

theorem Ruler.outerZero_iff (X) :
    Laws.OuterZero_d V.pairing V.w V.P X ↔
      V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X) := by
  refine ⟨fun g => ⟨g.1,r.of_outer_zero g⟩,?_⟩
  rintro ⟨s,n⟩
  refine ⟨s,fun L l => ?_⟩
  obtain ⟨ν,o,a,m,g⟩ := r.read_borel_law l
  obtain ⟨Y,d,h⟩ := (r.borel_null m s).mp (n ν o a m)
  exact ⟨Y,d,(g.zero l _).mpr h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
