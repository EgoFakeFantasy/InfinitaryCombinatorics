import DenseRegular
import YesMetaZFC.SetTheory.Combinatorics.Mildenberger

/-! Transport of the terminal family minima to the internal eventual order. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics
open YesMetaZFC.SetTheory.Combinatorics
variable {w X Y P N F p h s k b d α γ : M.Domain}


/-- Our strict cutoff n < i and the upstream non-strict cutoff k ≤ i
give the same relation, also for a nonstandard internal ω. -/
theoremₛ eventual (hw : M.IsOmega w) (f g : M.Domain) :
    LeStar M w f g ↔ Ev_le_d pairs w f g := by
  have ord := hw.isOrdinal kp
  constructor
  · rintro ⟨n,hn,test⟩
    obtain_dep ⟨k,sk,hk⟩ := hw.1.2 n hn
    refine ⟨k,hk,fun i hi after x y ix iy => (test i hi ?_ x y ix iy).symm⟩
    rcases ord.wellOrder.linear.compare i hi n hn with eq | lt | gt
    · exact (after ((sk i).mpr (.inr eq))).elim
    · exact (after ((sk i).mpr (.inl lt))).elim
    exact gt
  rintro ⟨n,hn,test⟩
  exact ⟨n,hn,fun i hi lt x y ix iy => (test i hi
    (fun bad => KP.mem_irrefl_d kp i ((ord.mem hi).transitive n lt i bad)) x y ix iy).symm⟩

theoremₛ unbounded (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w) (F : M.Domain) :
    UnboundedFamily pairs w F ↔ M.MemberSubset F N ∧ ¬ Ev_bound_d pairs w N F := by
  constructor
  · rintro ⟨sub,unb⟩
    refine ⟨fun f hf => (space f).mpr (sub f hf),?_⟩
    rintro ⟨g,hg,test⟩
    obtain_dep ⟨f,hf,no⟩ := unb g ((space g).mp hg)
    exact no ((eventual Z hw f g).mpr (test f hf))
  rintro ⟨sub,no⟩
  refine ⟨fun f hf => (space f).mp (sub f hf),fun g hg => ?_⟩
  apply Classical.byContradiction
  intro none
  exact no ⟨g,(space g).mpr hg,fun f hf => (eventual Z hw f g).mp
    (Classical.byContradiction fun fail => none ⟨f,hf,fail⟩)⟩

theoremₛ dominating (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w) (F : M.Domain) :
    DominatingFamily pairs w F ↔ Ev_dom_d pairs w N F := by
  constructor
  · rintro ⟨sub,dom⟩
    refine ⟨fun g hg => (space g).mpr (sub g hg),fun f hf => ?_⟩
    obtain_dep ⟨g,hg,le⟩ := dom f ((space f).mp hf)
    exact ⟨g,hg,(eventual Z hw f g).mp le⟩
  rintro ⟨sub,dom⟩
  refine ⟨fun g hg => (space g).mp (sub g hg),fun f hf => ?_⟩
  obtain_dep ⟨g,hg,le⟩ := dom f ((space f).mpr hf)
  exact ⟨g,hg,(eventual Z hw f g).mpr le⟩

theoremₛ b_number (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w) (b : M.Domain) :
    Values.UnbLeast_d pairs w b ↔ M.IsCardinal pairs b ∧ Ev_b_d pairs w N b := by
  rw [(Values.read_least pairs w b).2.1]
  constructor
  · rintro ⟨card,⟨F,cap,unb⟩,low⟩
    obtain ⟨sub,no⟩ := (unbounded Z hw space F).mp unb
    refine ⟨card,⟨F,sub,no,cap⟩,?_⟩
    rintro a lt ⟨A,ap,bad,small⟩
    exact low a lt A small ((unbounded Z hw space A).mpr ⟨ap,bad⟩)
  rintro ⟨card,⟨F,sub,no,cap⟩,low⟩
  refine ⟨card,⟨F,cap,(unbounded Z hw space F).mpr ⟨sub,no⟩⟩,?_⟩
  intro a lt A small unb
  obtain ⟨ap,bad⟩ := (unbounded Z hw space A).mp unb
  exact low a lt ⟨A,ap,bad,small⟩

theoremₛ d_number (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w) (d : M.Domain) :
    Values.DomLeast_d pairs w d ↔ M.IsCardinal pairs d ∧ Ev_d_d pairs w N d := by
  rw [(Values.read_least pairs w d).1]
  constructor
  · rintro ⟨card,⟨F,cap,dom⟩,low⟩
    refine ⟨card,⟨F,(dominating Z hw space F).mp dom,cap⟩,?_⟩
    rintro a lt ⟨A,hit,small⟩
    exact low a lt A small ((dominating Z hw space A).mpr hit)
  rintro ⟨card,⟨F,hit,cap⟩,low⟩
  exact ⟨card,⟨F,cap,(dominating Z hw space F).mpr hit⟩,fun a lt A small dom =>
    low a lt ⟨A,(dominating Z hw space A).mp dom,small⟩⟩

end Characteristics

end InfinitaryCombinatorics.CountableSupport
