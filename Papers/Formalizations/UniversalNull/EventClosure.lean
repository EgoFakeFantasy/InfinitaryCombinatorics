import Formalizations.UniversalNull.StageValue
import Formalizations.UniversalNull.Coordinates

/-! If the occurrences of conditions meet every dense set, their
regular-open values give a regular map. The underlying orders need
not themselves be separative. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z

section
variable (M : Structure.{u})
set_predicate Occurrences_d / occurrences_m (T R C S H) in M :=
  ⟪(∀ p ∈ T, ∃ x ∈ C, entry_sat_l(p,x,H)) ∧
    (∀ p ∈ T, ∀ q ∈ T, entry_sat_l(p,q,R) → ∀ x ∈ C, entry_sat_l(p,x,H) → entry_sat_l(q,x,H)) ∧
    (∀ p ∈ T, ∀ q ∈ T, ∀ x ∈ C, ∀ y ∈ C,
      entry_sat_l(p,x,H) → entry_sat_l(q,y,H) → cmp_sat_l(C,S,C,x,y) → cmp_sat_l(T,R,T,p,q)) ∧
    ∀ E, denseLabels_sat_l(T,R,E) → ∀ x ∈ C,
      ∃ y ∈ C, entry_sat_l(y,x,S) ∧ ∃ p ∈ T, p ∈ E ∧ entry_sat_l(p,y,H)⟫

set_predicate EventClosure_d / eventClosure_m (C S H p U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ C ∧
    ∀ y, below_sat_l(C,S,C,y,x) →
      ∃ d, below_sat_l(C,S,C,d,y) ∧ ∃ v ∈ C, entry_sat_l(p,v,H) ∧ entry_sat_l(d,v,S)⟫
end

variable (dst : Cond_order_d M C S C)
include dst Z

theoremₛ event_closure (H p : M.Domain) :
    ∃ U, Ropen_d C S C U ∧ EventClosure_d M C S H p U := by
  obtainₛ L,cut := ⟪d ∈ C | ∃ v ∈ C, entry_sat_l(p,v,H) ∧ entry_sat_l(d,v,S)⟫
  obtain_dep ⟨U,op,read⟩ := ropen_closure_l zf dst L
  refine ⟨U,op,?_⟩
  intro x
  rw [read x]
  constructor
  · rintro ⟨hx,_,dense⟩
    refine ⟨hx,?_⟩
    intro y yx
    obtain_dep ⟨d,dy,dl⟩ := dense y yx
    exact ⟨d,dy,((cut d).mp dl).2⟩
  rintro ⟨hx,meet⟩
  refine ⟨hx,properC hx,?_⟩
  intro y yx
  obtain_dep ⟨d,dy,hit⟩ := meet y yx
  exact ⟨d,dy,(cut d).mpr ⟨dy.1,hit⟩⟩

omit Z in
theoremₛ occurrence_mem (cl : EventClosure_d M C S H p U) (hx : M.mem x C)
    (occ : ent p x H) : M.mem x U :=
  (cl x).mpr ⟨hx,fun y yx => ⟨y,below_refl_l dst yx.1 yx.2.1,x,hx,occ,yx.2.2⟩⟩

theoremₛ occurrence_hit (cl : EventClosure_d M C S H p U)
    {Ω : M.Domain → Prop} (gen : Generic_d M C S C Ω) :
    (∃ x, Ω x ∧ M.mem x U) ↔ ∃ x, Ω x ∧ ent p x H := by
  constructor
  · rintro ⟨x,gx,xu⟩
    obtainₛ L,cut := ⟪d ∈ C | ∃ v ∈ C, entry_sat_l(p,v,H) ∧ entry_sat_l(d,v,S)⟫
    obtain_dep ⟨d,gd,dl⟩ := gen.meets x gx L (by
      intro y yx
      obtain_dep ⟨d,dy,hit⟩ := ((cl x).mp xu).2 y yx
      exact ⟨d,dy,(cut d).mpr ⟨dy.1,hit⟩⟩)
    obtain_dep ⟨_,v,hv,pv,dv⟩ := (cut d).mp dl
    exact ⟨v,gen.upward d v gd hv dv,pv⟩
  rintro ⟨x,gx,px⟩
  exact ⟨x,gx,occurrence_mem dst cl (gen.proper x gx).1 px⟩

variable (reg : Regular_d M C S B V z)
include reg

theoremₛ occurrence_map (T H : M.Domain) :
    ∃ F, fn F T B ∧ ∀ p U, ent p U F ↔ M.mem p T ∧ EventClosure_d M C S H p U := by
  obtainₛ F,ff,read := ⟪p ∈ T ↦ U ∈ B | eventClosure_sat_l(C,S,H,p,U)⟫ using pairs
  case total =>
    intro p _
    obtain_dep ⟨U,_,cl⟩ := event_closure Z dst H p
    exact ⟨U,cl⟩
  case unique =>
    exact fun _ _ U W cl cl' => Z.1.eq_of_same_members U W (fun x => (cl x).trans (cl' x).symm)
  case bound =>
    intro p W _ cl'
    obtain_dep ⟨U,op,cl⟩ := event_closure Z dst H p
    have eq := Z.1.eq_of_same_members U W (fun x => (cl x).trans (cl' x).symm)
    exact (reg.1 W).mpr (eq ▸ op)
  exact ⟨F,ff,read⟩

omit dst in
theoremₛ overlap_iff (hu : M.mem U B) (hw : M.mem W B) :
    Cmp_d M B V z U W ↔ ∃ x, M.mem x U ∧ M.mem x W := by
  constructor
  · rintro ⟨Y,⟨_,ne,yu⟩,yw⟩
    obtain_dep ⟨x,xy⟩ := nonempty_open Z reg ne
    exact ⟨x,((reg.2.2 Y U).mp yu).2.2 x xy,((reg.2.2 Y W).mp yw).2.2 x xy⟩
  rintro ⟨x,xu,xw⟩
  obtain_dep ⟨Y,op,meet⟩ := ropen_inter_l zf ((reg.1 U).mp hu) ((reg.1 W).mp hw)
  have hy := (reg.1 Y).mpr op
  have xy := (meet x).mpr ⟨xu,xw⟩
  exact ⟨Y,⟨hy,fun eq => reg.2.1 x (eq ▸ xy),
    (reg.2.2 Y U).mpr ⟨hy,hu,fun d hd => ((meet d).mp hd).1⟩⟩,
    (reg.2.2 Y W).mpr ⟨hy,hw,fun d hd => ((meet d).mp hd).2⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
