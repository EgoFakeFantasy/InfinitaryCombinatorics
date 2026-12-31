import Formalizations.UniversalNull.ValuedPull
import Formalizations.UniversalNull.QuotientPanel

/-! The fibre equivalence carries the probability supplied on the
old quotient to the actual relative product, preserving each value. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}

include Z in
theoremₛ change_target (map : Dmap_d X H C Q V D F)
    (sub : M.MemberSubset Q D) (res : Restricted_d M Q V R) :
    Dmap_d X H C Q R Q F := by
  have valid c d (cd : ent c d F) := (map.domain c d cd).2.1
  refine ⟨map.total,fun c d cd => ⟨(map.domain c d cd).1,valid c d cd,proper Z (valid c d cd)⟩,
    map.functional,?_,?_,?_⟩
  · intro c b d a cd ba cb
    exact (res d a).mpr ⟨valid c d cd,valid b a ba,map.mono c b d a cd ba cb⟩
  · rintro c b d a cd ba ⟨t,td,ta⟩
    exact map.compat c b d a cd ba ⟨t,
      ⟨td.1,proper Z (sub t td.1),((res t d).mp td.2.2).2.2⟩,((res t a).mp ta).2.2⟩
  intro d hd _
  obtain_dep ⟨c,a,ca,ad⟩ := map.dense d hd (proper Z (sub d hd))
  exact ⟨c,a,ca,(res a d).mpr ⟨valid c a ca,hd,ad⟩⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate FibreState_d / fibreState_m () bound in M using K₀ :=
  ⟪∀ w D V E J I T p q C H G, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → cond_order_sat_l(E,J,E) → cond_order_sat_l(I,T,I) →
    projection_sat_l(D,V,I,T,p) → projection_sat_l(E,J,I,T,q) →
    grid_sat_l(D,V,E,J,p,q,C,H) → factorFilter_sat_l(E,J,G) →
    ∃ X Q F, fibreOrders_sat_l(D,E,C,p,q,T,G,X,Q,F) ∧ cond_order_sat_l(X,H,C) ∧
      ∀ R A S z f, restricted_sat_l(Q,V,R) → cond_order_sat_l(Q,R,Q) →
        regular_sat_l(Q,R,A,S,z) → BooleanZF.cba_sat_l(A,S,z) →
        probability_sat_l(w,A,S,z,f) → valuedPull_sat_l(w,X,H,C,F,A,S,z,f)⟫
end

theoremₛ fibre_state_in_model : FibreState_d pairs := by
  intro w D V E J I T p q C H G _ od oe oi left right grid filter
  obtain_dep ⟨X,Q,F,parts⟩ := fibre_orders Z grid G T
  have map := dense_fibre Z od oe oi left right grid filter parts
  have ox := Insertion.restrict_order (Insertion.order Z grid od oe) (fun x h => ((parts.1 x).mp h).1)
  refine ⟨X,Q,F,parts,ox,?_⟩
  intro R A S z f res oq reg alg prob
  exact valued_pull Z ox oq (change_target Z map (fun d h => ((parts.2.1 d).mp h).1) res)
    reg alg prob

def fibreState : Sentence := ⟨fibreState_m,fibreState_m_freeClosed⟩

theoremₛ derives_fibreState : Derives ZFC fibreState := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (fibreState_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (fibre_state_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
