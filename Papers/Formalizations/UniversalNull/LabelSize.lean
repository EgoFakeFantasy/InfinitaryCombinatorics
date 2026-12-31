import Formalizations.UniversalNull.LabelRows
import Formalizations.UniversalNull.InternalFamilies

/-! An internal countable list at each point, with every pair
covered in one of the two directions, bounds the whole set by aleph
one. The general form uses an arbitrary infinite bound on the lists. -/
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
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "card" => M.CardinalLessOrEqual pairs
variable {w I R A κ i : M.Domain}

theoremₛ LabelRows_d.countable (g : LabelRows_d M w I R) (m : M.mem i I)
    (s : M.MemberSubset A I) (v : ∀ y, M.mem y A → ∃ n, M.mem n w ∧ TernaryRel_d M R i n y) :
    card A w := by
  let ρ := ((Definable.nilEnv w).push R).push i
  let φ : BinarySchema 2 := {code := closedₛ ternaryRel_m (.bound 3) (.bound 2) .newest (.bound 1)}
  have read y n : φ.denote ρ y n ↔ TernaryRel_d M R i n y :=
    readₛ ternaryRel_sat_l M Z.1 ((ρ.push y).push n) (.bound 3) (.bound 2) .newest (.bound 1)
  obtain_dep ⟨f,h,p⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := w) (by
    intro y a
    obtain_dep ⟨n,u,k⟩ := v y a
    exact ⟨n,u,(read y n).mpr k⟩)
  exact ⟨f,h,fun x y n a b => g.2 i m x (s _ (h.input_mem_of_pairMember a))
    y (s _ (h.input_mem_of_pairMember b)) n (h.output_mem_of_pairMember a)
    ((read x n).mp (p x n a)) ((read y n).mp (p y n b))⟩

theoremₛ LabelRows_d.cover (g : LabelRows_d M w I R) (s : M.MemberSubset A I)
    (l : ¬ card A w) :
    ∃ H, card H A ∧ M.IsUnionOf I H ∧ ∀ X, M.mem X H → card X w := by
  obtainₛ F,_graph,t := ⟪i,y ∈ I | ∃ n ∈ w, ternaryRel_sat_l(R,i,n,y)⟫ using pairs
  have r i y : EdgeRel_d M F i y ↔
      M.mem i I ∧ M.mem y I ∧ ∃ n, M.mem n w ∧ TernaryRel_d M R i n y :=
    (edge_entry _ _ _).trans (t i y)
  obtain_dep ⟨H,size,e⟩ := collect_fibers Z A F I
  refine ⟨H,size,total_union Z e ?_,?_⟩
  · intro y
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    by_contra b
    apply l (g.countable Z h s ?_)
    intro i a
    obtain_dep ⟨n,u,k⟩ := g.1 i (s i a) y h
    exact ⟨n,u,k.resolve_left fun m => b ⟨i,a,(r _ _).mpr ⟨s i a,h,n,u,m⟩⟩⟩
  intro X k
  obtain_dep ⟨i,a,b⟩ := (e _).mp k
  exact g.countable Z (s i a) (fun y m => ((b y).mp m).1)
    (fun y m => ((r i y).mp ((b y).mp m).2).2.2)

theoremₛ LabelRows_d.bound_infinite {ω₀ : M.Domain} (g : LabelRows_d M w I R) (hw : M.IsOmega ω₀)
    (one : M.IsCardinal pairs κ) (lt : ¬ card κ w) (wκ : card w κ) (inf : card ω₀ κ) :
    card I κ := by
  obtain_dep ⟨a,h⟩ := ZFC.cardinal_rep_l pairs Z I
  have le : card I a := by
    obtain_dep ⟨f,k⟩ := h.2.symm zf pairs
    exact ⟨f,k.1⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) h.1.1 one.1 with e|m|m
  · exact e ▸ le
  · exact CantorMass.trans Z le (CantorMass.inc Z (one.1.transitive.memberSubset m))
  obtain_dep ⟨j,b⟩ := h.2
  obtain_dep ⟨f,k⟩ := CantorMass.trans Z
    (CantorMass.inc Z (h.1.1.transitive.memberSubset m)) (show card a I from ⟨j,b.1⟩)
  obtainₛ S,p := ⟪ranₛ(f)⟫
  have u : M.MemberSubset S I := by
    intro i d
    obtain_dep ⟨x,t⟩ := (p i).mp d
    exact k.1.output_mem_of_pairMember t
  have l : ¬ card S w := by
    intro d
    refine lt
      (CantorMass.trans Z ⟨f,⟨k.1.1,k.1.2.1,?_⟩,k.2⟩ d)
    intro i a
    obtain_dep ⟨x,_,t⟩ := k.1.2.2 _ a
    exact ⟨x,(p x).mpr ⟨i,t⟩,t⟩
  obtain_dep ⟨H,d,x,c⟩ := g.cover Z u l
  exact ZFC.infinite_union_l pairs Z hw ⟨one,inf⟩
    (CantorMass.trans Z d (family_size Z k.1 p)) x
    (fun Y y => CantorMass.trans Z (c Y y) wκ)

theoremₛ LabelRows_d.bound (g : LabelRows_d M w I R) (hw : M.IsOmega w)
    (one : M.IsHartogsNumber pairs κ w) : card I κ := by
  have wκ : card w κ :=
    CantorMass.inc Z (one.1.transitive.memberSubset
      ((one.2 _ (hw.isOrdinal (ZF.modelsKP zf))).mpr (CantorMass.refl Z w)))
  exact g.bound_infinite Z hw (one.isCardinal zf pairs)
    (one.not_cardinalLessOrEqual (ZF.modelsKP zf)) wκ wκ

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
