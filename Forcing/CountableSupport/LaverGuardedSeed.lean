import LaverGuardedStep
import GuardedPreservation

/-! Uniform data for all adjacent Laver steps. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- All successor data are chosen in the ground. The two selectors
for stage presentations and charts depend on the iteration. The
name selector for the club sees only the row and the ground ω. -/
theorem laver_guarded_seed (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {G} {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Laver.formula)) ρ δ F G)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) :
    LiftedSplitSuccessors Z ω b δ F G γ D := by
  intro P
  have sys := it.1
  obtain_dep ⟨f,fn,pick⟩ := step_selector Z (Definable.nameSchema Laver.formula) ρ δ F G b
  obtain_dep ⟨g,charts⟩ := chart_selector Z sys fn ω P
  obtain_dep ⟨c,cw,_⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base ω
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members o b (fun i => iff_of_false (empty i) (sys.empty i))
  have zero : M.mem b ω := eq ▸ ho
  have refl := ZF.exists_inclusionInjection zf pairs (show M.MemberSubset ω ω from fun _ h => h)
  obtain_dep ⟨Q,count,seed⟩ := add_four Z hw refl ω F G c
  obtain_dep ⟨κ,W,reg,lt,layer,cover⟩ := ZFC.h_cover_l pairs Z hw Q
  have tr := ZF.h_transitive_l pairs zf layer
  have closed : PairClosed M W := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt layer xy hx hy
  obtain ⟨_,wk,fk,gk,_⟩ := seed W (tr Q cover)
  obtain_dep ⟨h,club⟩ := name_selector Z baseSchema b W
  obtain_dep ⟨Y,size,seed'⟩ := add_four Z hw count f g h c
  refine ⟨Y,size,?_⟩
  intro χ I N hull yn wn fn' gn _ w v lift prep X _ α B R β D' V' an bn le succ hb hr hd' hv'
  obtain ⟨_,nf,ng,nh,nc⟩ := seed' N yn
  obtain_dep ⟨A,T,t,L,C,S,y,p,raw,pool,two,repr,by',key,code,_,tn,cn,link⟩ :=
    read_presentation Z Laver.ordered it hull fn nf pick bn succ hb hr hd' hv'
  have last := sys.links β γ D' V' D V hd' hv' hd hv le
  exact laver_guarded_step Z enum onto hull an tn cn (hull_lookup Z hull sys.conditions.2.1 fn' bn hd')
    (sys.stages α B R hb hr) (sys.stages β D' V' hd' hv') two pool repr link closed club nh
    ⟨(trans_entry_l tr fk hb).2,hull_lookup Z hull sys.conditions.2.1 fn' an hb⟩
    ⟨(trans_entry_l tr gk hr).2,hull_lookup Z hull sys.relations.2.1 gn an hr⟩ ⟨wk,wn⟩
    lift ((sys.conditions.2.2 α).mpr ⟨B,hb⟩) hb hr cw nc zero raw
    (prep.1 β D' V' bn hd' hv' last.mem)
    (charts χ I N hull ng α B R β D' V' A t C y p bn succ hb hr hd' hv' by' key code T L S two repr)

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
