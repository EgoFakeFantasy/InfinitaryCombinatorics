import Formalizations.UniversalNull.PrefixReindex
import Formalizations.UniversalNull.KeyGroup

/-! A bounded piecewise replacement acts by an automorphism on the
actual forest order and on its regular-open algebra. -/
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

theoremₛ reindex_unique (sys : System_d pairs w P X T R b D V)
    (pieces : Pieces_d pairs w P X N f) (hq : M.mem q D) (hr : M.mem r D)
    (pq : Reindexed_d M w P f p q) (pr : Reindexed_d M w P f p r) : q = r := by
  apply label_ext Z sys.1 ((sys.2.1 q).mp hq).1 ((sys.2.1 r).mp hr).1
  intro k hk x hx a
  obtain_dep ⟨l,hl,y,hy,xy⟩ := point_at Z sys.1 pieces hk hx
  exact (pq k hk x hx l hl y hy xy a).trans (pr k hk x hx l hl y hy xy a).symm

theoremₛ reindex_mono (sys : System_d pairs w P X T R b D V)
    (pieces : Pieces_d pairs w P X N f) (hr : M.mem r D) (hs : M.mem s D)
    (pr : Reindexed_d M w P f p r) (qs : Reindexed_d M w P f q s)
    (pq : ent p q V) : ent r s V := by
  refine (sys.2.2 r s).mpr ⟨hr,hs,?_⟩
  intro k hk x hx a c ax cx
  obtain_dep ⟨l,hl,y,hy,xy⟩ := point_at Z sys.1 pieces hk hx
  exact ((sys.2.2 p q).mp pq).2.2 l hl y hy a c
    ((pr k hk x hx l hl y hy xy a).mp ax) ((qs k hk x hx l hl y hy xy c).mp cx)

theoremₛ forest_motion (hw : M.IsOmega w) (power : pow P w) (hN : M.mem N w)
    (sys : System_d pairs w P X T R b D V) (pieces : Pieces_d pairs w P X N f) :
    ∃ g, Aut_d M D V D g ∧ ∀ p q, ent p q g ↔
      M.mem p D ∧ M.mem q D ∧ Reindexed_d M w P f p q := by
  obtain_dep ⟨h,inv,back⟩ := reverse_pieces Z pieces
  have reverse p q : Reindexed_d M w P f p q ↔ Reindexed_d M w P h q p :=
    ⟨fun r k hk x hx l hl y hy xy a => (r l hl y hy k hk x hx ((back k x l y).mp xy) a).symm,
     fun r k hk x hx l hl y hy xy a => (r l hl y hy k hk x hx ((back l y k x).mpr xy) a).symm⟩
  obtainₛ g,fn,graph := ⟪p ∈ D ↦ q ∈ D | q ∈ D ∧ reindexed_sat_l(w,P,f,p,q)⟫ using pairs
  case total => exact fun _ hp => reindex Z hw power hN sys pieces hp
  case unique => exact fun _ _ _ _ a c => reindex_unique Z sys pieces a.1 c.1 a.2 c.2
  have bij : M.IsSetBijectionFromTo pairs g D D := by
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro p q r pr qr
      obtain ⟨hp,_,a⟩ := (graph p r).mp pr
      obtain ⟨hq,_,c⟩ := (graph q r).mp qr
      exact reindex_unique Z sys inv hp hq ((reverse p r).mp a) ((reverse q r).mp c)
    intro q hq
    obtain_dep ⟨p,hp,qp⟩ := reindex Z hw power hN sys inv hq
    exact ⟨p,hp,(graph p q).mpr ⟨hp,hq,(reverse p q).mpr qp⟩⟩
  refine ⟨g,aut_of_bij_l Z.1 (KP.exists_pair kp) bij ?_ ?_,graph⟩
  · intro p q r s pr qs
    obtain ⟨hp,hr,a⟩ := (graph p r).mp pr
    obtain ⟨hq,hs,c⟩ := (graph q s).mp qs
    exact ⟨reindex_mono Z sys pieces hr hs a c,
      reindex_mono Z sys inv hp hq ((reverse p r).mp a) ((reverse q s).mp c)⟩
  intro p q pq
  exact ⟨fun e => (KP.mem_irrefl_d kp D (e ▸ fn.input_mem_of_pairMember pq)).elim,
    fun e => (KP.mem_irrefl_d kp D (e ▸ fn.output_mem_of_pairMember pq)).elim⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate LocalAction_d / localAction_m () bound in M using K₀ :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ x ∈ T, entry_sat_l(x,b,R)) →
    ∃ X D V A S z, system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      regular_sat_l(D,V,A,S,z) ∧ BooleanZF.cba_sat_l(A,S,z) ∧
      ∀ N ∈ w, ∀ f, pieces_sat_l(w,P,X,N,f) →
        ∃ g h, aut_sat_l(D,V,D,g) ∧
          (∀ p q, entry_sat_l(p,q,g) ↔ p ∈ D ∧ q ∈ D ∧ reindexed_sat_l(w,P,f,p,q)) ∧
          lift_sat_l(D,A,S,g,h)⟫
end

theoremₛ local_action_in_model : LocalAction_d pairs := by
  intro w P T R b hw power labels hb top
  obtain_dep ⟨X,D,V,_,sys,od,_⟩ := homogeneous_in_model Z w P T R b hw power labels hb top
  obtain_dep ⟨A,S,z,fam,empty,ord,big⟩ := ropen_completion_l zf od
  have reg : Regular_d M D V A S z := ⟨fam,empty,ord⟩
  refine ⟨X,D,V,A,S,z,sys,od,reg,big,?_⟩
  intro N hN f pieces
  obtain_dep ⟨g,aut,read⟩ := forest_motion Z hw power hN sys pieces
  obtain_dep ⟨h,lift⟩ := lift_motion Z od reg aut
  exact ⟨g,h,aut,read,lift⟩

def localAction : Sentence := ⟨localAction_m,localAction_m_freeClosed⟩

theoremₛ derives_localAction : Derives ZFC localAction := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (localAction_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (local_action_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
