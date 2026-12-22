import Formalizations.UniversalNull.PrefixRepresentation

/-! Countable action of all bounded piecewise prefix replacements
on the completed forest. Both carriers and the representation are sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Support

theoremₛ group_action (hw : M.IsOmega w) (power : pow P w)
    (sys : System_d pairs w P X T R b D V) (reg : Regular_d M D V A S z)
    (fam : Family_d pairs w P X F) (act : Acts_d pairs w P D V A S F G r) :
    ∃ U, Action_d pairs A S G U := by
  obtainₛ U,cut := ⟪x ∈ A | ∀ h ∈ G, entry_sat_l(x,x,h)⟫
  have useMap n (hn : M.mem n w) f (fp : Pieces_d pairs w P X n f) :
      ∃ h, M.mem h G ∧ Induces_d pairs w P D V A S f h := by
    obtain_dep ⟨h,hh,fh⟩ := act.1.2.2 f ((fam f).mpr ⟨n,hn,fp⟩)
    exact ⟨h,hh,((act.2.2 f h).mp fh).2⟩
  have decode h (hh : M.mem h G) :
      ∃ f n, M.mem n w ∧ Pieces_d pairs w P X n f ∧ Induces_d pairs w P D V A S f h := by
    obtain_dep ⟨f,fh⟩ := (act.2.1 h).mp hh
    obtain ⟨hf,rep⟩ := (act.2.2 f h).mp fh
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    exact ⟨f,n,hn,fp,rep⟩
  refine ⟨U,?_,?_,?_,?_,cut⟩
  · intro h hh
    obtain_dep ⟨_,_,_,_,_,_,_,lift⟩ := decode h hh
    exact ⟨lift.1,lift.2.2⟩
  · intro x hx
    obtain_dep ⟨N,hN,f,fp,id⟩ := identity_pieces Z hw P X
    obtain_dep ⟨h,hh,i,ai,gi,li⟩ := useMap N hN f fp
    refine ⟨h,hh,write_motion Z ai li reg hx hx ?_⟩
    intro p q pq
    have hp := (ai.domain p q pq).1
    have pp : ent p p i := by
      refine (gi p p).mpr ⟨hp,hp,?_⟩
      intro k _ u _ l _ v _ uv c
      obtain ⟨rfl,rfl⟩ := id k u l v uv
      exact Iff.rfl
    rw [ai.functional p q p pq pp]
  · rintro x y ⟨a,ha,xy⟩
    obtain_dep ⟨f,n,hn,fp,first⟩ := decode a ha
    obtain_dep ⟨g,gp,back⟩ := reverse_pieces Z fp
    obtain_dep ⟨c,hc,second⟩ := useMap n hn g gp
    exact ⟨c,hc,image_inverse Z reg first second back xy⟩
  rintro x y v ⟨a,ha,xy⟩ ⟨c,hc,yv⟩
  obtain_dep ⟨f,n,hn,fp,first⟩ := decode a ha
  obtain_dep ⟨g,m,hm,gp,second⟩ := decode c hc
  obtain_dep ⟨B,hB,h,hp,comp⟩ := compose_pieces Z hw power sys.1 hn hm fp gp
  obtain_dep ⟨d,hd,third⟩ := useMap B hB h hp
  exact ⟨d,hd,image_comp Z sys reg gp first second third comp xy yv⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate CountablePieces_d / countablePieces_m () bound in M using K₀ :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ x ∈ T, entry_sat_l(x,b,R)) →
    ∃ X D V A S z F G r U, system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      regular_sat_l(D,V,A,S,z) ∧ BooleanZF.cba_sat_l(A,S,z) ∧
      family_sat_l(w,P,X,F) ∧ acts_sat_l(w,P,D,V,A,S,F,G,r) ∧
      action_sat_l(A,S,G,U) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(G,w)⟫

theoremₛ countablePieces_in_model : CountablePieces_d pairs := by
  intro w P T R b hw power labels hb top
  obtain_dep ⟨X,D,V,A,S,z,sys,od,reg,big,_⟩ := local_action_in_model Z w P T R b hw power labels hb top
  obtain_dep ⟨F,fam⟩ := family_exists Z w P X
  obtain_dep ⟨G,r,act,gf⟩ := acts_exists Z hw power sys od reg fam
  obtain_dep ⟨U,action⟩ := group_action Z hw power sys reg fam act
  have small := count_maps Z hw sys.1 (F := F) (fun f => (fam f).mp)
  exact ⟨X,D,V,A,S,z,F,G,r,U,sys,od,reg,big,fam,act,action,small,CantorMass.trans Z gf small⟩

def countablePieces : Sentence := ⟨countablePieces_m,countablePieces_m_freeClosed⟩

theoremₛ derives_countablePieces : Derives ZFC countablePieces := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (countablePieces_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (countablePieces_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
