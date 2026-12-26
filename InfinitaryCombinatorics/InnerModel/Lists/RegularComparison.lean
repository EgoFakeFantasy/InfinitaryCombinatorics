import InfinitaryCombinatorics.InnerModel.Lists.GroundCut

/-! # Short clubs from a regular final comparison

The common club depends only on a seed bound. The predicate in the
generated source may vary with the point. The conclusion includes
all initial segments of the club, as elements of the source.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ r F s d a β Y J R H A : M.Domain}

theoremₛ fixed_height_club (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (rm : M.mem r μ) :
    ∃ D, Oc_club_d μ D ∧ ∀ β, M.mem β D → M.mem r β ∧ M.IsOrdinalMultiplication I β w β := by
  haveₛ⟨T,lt⟩ := ja_value_exists_l K₀ r μ
  haveₛ⟨D,cd,hit⟩ := ja_number_club_l Z hw wm reg lt rm
  refine ⟨D,cd,?_⟩
  intro γ gd
  haveₛ⟨rg,lim,atγ⟩ := hit γ gd
  haveₛ⟨U,lu⟩ := ja_value_exists_l K₀ r γ
  haveₛ⟨δ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I w lim.1
  have ht := ja_height_l Z hw lim.1 mul lu
  have eq := Z.1.eq_of_same_members δ γ fun x => (ht x).trans ((atγ U lu).1 x).symm
  exact ⟨rg,eq ▸ mul⟩

theoremₛ FirstReaching.short (first : FirstReaching k w μ r F β s d a Y)
    (hw : M.IsOmega w) (lc : M.IsLimitOrdinal χ)
    (cb : M.mem χ β) (rb : M.mem r β) (mul : M.IsOrdinalMultiplication I β w β)
    (rows : RegionCharts k χ μ H J R) (lo : LowerRows (M := M) χ μ J R F β a)
    (cut : RegularCut (M := M) Y β) (early : EarlySubsets I A β Y) :
    ∃ X, EarlySubsets I A β X ∧ ShortCuts I χ β X := by
  haveₛ⟨_,X,U,_,ρ,p,tag,m,rho,_,gen⟩ := first.1
  have cmp := first.2.2.1
  haveₛ⟨_,_,V,code,ux,run⟩ := cmp.2.2
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag code
  have it := m.2.1
  have st := it.stage_l Z
  haveₛ⟨α,o,lx⟩ := st.level
  have bd := first.2.1
  have bx : M.mem β X := by
    rcases KP.ordinal_trichotomy_l k cut.1.1 st.ordinal with eq | lt | gt
    · exact eq.symm ▸ st.index
    · exact ja_value_trans_l K₀ lx _ st.index _ lt
    · exact (KP.mem_irrefl_d k _ (bd _ gt)).elim
  have num := lo.local_size C rows it run (cmp.1.level_l Z).1 cmp.2.1 cut.1 cb bd
  haveₛ⟨P,lv⟩ := ja_value_exists_l K₀ U β
  have ht := ja_height_l Z hw cut.1.1 mul lv
  refine ⟨X,early.ground Z it run bd,?_⟩
  exact (cut.ground Z it ux run bd).generated Z hw lc cb lv ht num o lx bx
    (cut.1.1.transitive _ rb _ rho) gen.2.2.2

end InfinitaryCombinatorics.DoddJensen.Guessing
