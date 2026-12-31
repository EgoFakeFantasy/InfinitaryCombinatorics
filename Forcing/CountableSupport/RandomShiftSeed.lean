import RandomTransport
import RandomReadSeed

/-! One pair of selectors for every linked triple of member rows. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
include Z in
/-- Enough room for all finite tuples built from four parameters
and the elements of their transitive closures. -/
theoremₛ large (hw : M.IsOmega w) (A B C D : M.Domain) :
    ∃ K, M.TransitiveSet K ∧ PairClosed M K ∧ M.mem w K ∧ M.mem A K ∧
      M.mem B K ∧ M.mem C K ∧ M.mem D K := by
  obtain_dep ⟨a,ab⟩ := pairs.total A B
  obtain_dep ⟨c,cd⟩ := pairs.total C D
  obtain_dep ⟨X,tag⟩ := RandomTree.tag Z w a c
  obtain_dep ⟨κ,K,reg,lt,layer,cover⟩ := ZFC.h_cover_l pairs Z hw X
  have tr := ZF.h_transitive_l pairs zf layer
  have closed : PairClosed M K := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt layer xy hx hy
  obtain_dep ⟨u,uc,wa⟩ := tag
  obtain ⟨uk,ck⟩ := trans_kpair_l tr cover uc
  obtain ⟨wk,ak⟩ := trans_kpair_l tr uk wa
  obtain ⟨ha,hb⟩ := trans_kpair_l tr ak ab
  exact ⟨K,tr,closed,wk,ha,hb,trans_kpair_l tr ck cd⟩

def ShiftReady (w b J F T A N : M.Domain) : Prop :=
  ∀ α B R β C S γ D V, M.mem α N → M.mem β N → M.mem γ N →
    ent α B F → ent α R T → ent β C F → ent β S T → ent γ D F → ent γ V T →
    M.MemberSubset D A → Row_link_d pairs β C S D V →
    ∀ Q U i Y, M.mem Q N → Stock_d M w D V Q → M.mem U N → Decisions_d M w D V U →
      M.mem i w → M.mem Y N → Dense_set_d M D V D Y →
      ∃ f, Transport Z w b J N β C S D V Q U i Y f ∧ CanShift Z w b B R D Q N f

/-- Select the ground transformation, then the lifted reindexing
operator. This order allows the second parameter space to contain
the full range of the first selector, including its forcing names. -/
theoremₛ shift_seed (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (sys : Row_system_d pairs δ F T b) (J A : M.Domain) :
    ∃ L, ∀ χ I N, Hsub_d pairs w χ I N → M.mem w N → M.mem F N → M.mem T N → M.mem L N →
      ∀ u v, Hlift_d M w δ F T b χ I N u v → ShiftReady Z w b J F T A N := by
  obtain_dep ⟨P,sup⟩ := room Z w A
  obtainₛ P',powP := ⟪𝒫(P)⟫
  obtainₛ A',powA := ⟪𝒫(A)⟫
  obtain_dep ⟨K,tr,closed,wk,fk,tk,pk,ak⟩ := large Z hw F T P' A'
  obtain_dep ⟨g,funcG,selectG⟩ := shift_selector Z w b J K
  obtain_dep ⟨H,trans,cl,wh,fh,th,gh,_⟩ := large Z hw F T g K
  obtain_dep ⟨d,sel⟩ := name_selector Z postcompose b H
  obtain_dep ⟨L,gd⟩ := pairs.total g d
  refine ⟨L,?_⟩
  intro χ I N hull wn fn tn ln u v lift α B R β C S γ D V an bn gn hb hr hc hs hd hv sub link
    Q U i Y qn bank un dec hi yn denseY
  obtain ⟨ng,nd⟩ := hull_coords Z hull ln gd
  have qk := tr P' pk Q ((powP Q).mpr (sup D V Q sub bank))
  have yk := tr A' ak Y ((powA Y).mpr (fun p hp => sub p (denseY.1 p hp).1))
  have left {a c} (n : M.mem a N) (e : ent a c F) : Inside M K N c :=
    ⟨(trans_entry_l tr fk e).2,hull_lookup Z hull sys.conditions.2.1 fn n e⟩
  have right {a c} (n : M.mem a N) (e : ent a c T) : Inside M K N c :=
    ⟨(trans_entry_l tr tk e).2,hull_lookup Z hull sys.relations.2.1 tn n e⟩
  obtain_dep ⟨a,ha,key⟩ := inside_context Z hull closed ⟨(trans_entry_l tr fk hc).1,bn⟩
    (left bn hc) (right bn hs) (left gn hd) (right gn hv) ⟨qk,qn⟩
    ⟨tr Q qk U ((bank U).mpr dec),un⟩ ⟨tr w wk i hi,hull_nat Z hull wn i hi⟩ ⟨yk,yn⟩
  obtain_dep ⟨c,ac,mapC⟩ := selectG a ha.1 (shift_map Z enum onto hw hi (sys.stages β C S hc hs)
    (sys.stages γ D V hd hv).order link bank dec denseY key J)
  have cn := hull_lookup Z hull funcG ng ha.2 ac
  obtain_dep ⟨W,f,code,box,move⟩ := transport Z key hull cn mapC
  obtain ⟨wp,fp⟩ := trans_kpair_l trans (trans_entry_l trans gh ac).2 code
  exact ⟨f,move,can_shift Z hull cl sel nd (sys.stages α B R hb hr)
    ⟨(trans_entry_l trans fh hb).2,(left an hb).2⟩
    ⟨(trans_entry_l trans th hr).2,(right an hr).2⟩ ⟨wh,wn⟩
    ⟨wp,(hull_coords Z hull cn code).1⟩ ⟨fp,move.member⟩ box move lift
    ((sys.conditions.2.2 α).mpr ⟨B,hb⟩) an hb hr⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
