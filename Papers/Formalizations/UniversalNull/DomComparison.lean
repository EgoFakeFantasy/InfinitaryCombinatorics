import InfinitaryCombinatorics.Forcing.Boolean.BaireValues
import Formalizations.UniversalNull.LabelSize

/-! The full family of tag lists injects all reals. If the index set of
those lists had size below aleph two, the continuum could not be aleph three. -/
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
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values

variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "card" => M.CardinalLessOrEqual pairs
variable {w P a k c K T R : M.Domain}

theoremₛ hartogs_successor (h : M.IsHartogsNumber pairs k a) (o : M.IsOrdinal a) :
    M.IsCardinalSuccessor pairs k a := by
  refine ⟨h.isCardinal zf pairs,(h.2 a o).mpr (CantorMass.refl Z a),?_⟩
  intro b s t
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) h.1 s.1 with e|m|m
  · exact .inl e
  · exact .inr m
  exact (ZF.cardinal_not_le_member_l pairs zf s t ((h.2 b s.1).mp m)).elim

theoremₛ list_index_lower (hw : M.IsOmega w)
    (one : M.IsHartogsNumber pairs a w) (two : M.IsHartogsNumber pairs k a)
    (big : M.mem k c) (ct : M.IsCardinalOf pairs c P)
    (r : LabelRows_d M K T R) (all : card P T) : card k K := by
  by_contra e
  obtain_dep ⟨b,t⟩ := ZFC.cardinal_rep_l pairs Z K
  have kt : card K k := by
    obtain_dep ⟨f,h⟩ := t.2.symm zf pairs
    have l : card K b := ⟨f,h.1⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) t.1.1 two.1 with u|m|m
    · exact u ▸ l
    · exact CantorMass.trans Z l (CantorMass.inc Z (two.1.transitive.memberSubset m))
    obtain_dep ⟨g,s⟩ := t.2
    exact (e (CantorMass.trans Z (CantorMass.inc Z (t.1.1.transitive.memberSubset m))
      ⟨g,s.1⟩)).elim
  have wa := (one.2 _ (hw.isOrdinal (ZF.modelsKP zf))).mpr (CantorMass.refl Z _)
  have ak := (two.2 _ one.1).mpr (CantorMass.refl Z _)
  have wk := CantorMass.inc Z (two.1.transitive.memberSubset (two.1.transitive _ ak _ wa))
  have tk := r.bound_infinite Z hw (two.isCardinal zf pairs) e kt wk
  obtain_dep ⟨f,h⟩ := ct.2
  exact ZF.cardinal_not_le_member_l pairs zf ct.1 big
    (CantorMass.trans Z (show card c P from ⟨f,h.1⟩) (CantorMass.trans Z all tk))

theoremₛ lower_dom_mono (g : BelowDom_d pairs w K) (s : card k K) :
    BelowDom_d pairs w k :=
  fun X m v => g X (CantorMass.trans Z m s) v

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
