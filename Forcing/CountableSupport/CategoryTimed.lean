import CategoryTrials
import CategoryPartial

/-! Run the prediction algorithm with a varying upper bound on the next state. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
open WidthCoding

section
variable (M : Structure.{u})

set_predicate Timed_d / timed_m (w J E K p n k j) in M :=
  ⟪j ∈ w ∧ move_sat_l(J,k,j) ∧
    (∀ m y, Formula.satisfies_isSuccessor_iff(m,n) → entry_sat_l(m,y,K) → j ∈ y) ∧
    ∃ z, entry_sat_l(n,z,p) ∧ WidthCoding.readsDigit_sat_l(E,k,j,z)⟫

set_predicate TimedStep_d / timedStep_m (w J E K f p n k j) in M :=
  ⟪Timed_d(w,J,E,K,p,n,k,j) ∨
    (¬ (∃ r, Timed_d(w,J,E,K,p,n,k,r)) ∧ entry_sat_l(k,j,f))⟫
end

theoremₛ timed_play (hw : M.IsOmega w) (code : Codes pairs w E)
    (env : Envelope pairs w f g K) (ff : M.IsSetFunctionFromTo pairs f w w)
    (defaultMove : ∀ k j, Entry_d M k j f → Move_d M J k j)
    (fp : M.IsSetFunctionFromTo pairs p w w) :
    ∃ F, Motion pairs w J K F (Timed_d M w J E K p) := by
  let ρ := ((((((Definable.nilEnv w).push w).push J).push E).push K).push f).push p
  let φ : UnarySchema (6+2) := {
    code := closedₛ timedStep_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n k j : φ.denote ((ρ.push n).push k) j ↔ TimedStep_d M w J E K f p n k j :=
    readₛ timedStep_sat_l M Z.1 (((ρ.push n).push k).push j)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  exact play_bounded Z hw code env ff defaultMove fp φ ρ
    (Timed_d M w J E K p) rel (fun _ _ _ hit => ⟨hit.1,hit.2.1,hit.2.2.2⟩)
    (fun _ m _ _ _ y nm _ my _ hit => hit.2.2.1 m y nm my)

/-- Only matches on usable trials count. False predictions elsewhere
cannot move the state beyond the next envelope. -/
theoremₛ timed_visit (plan : Schedule pairs w S J)
    (env : Envelope pairs w f g K) (run : Motion pairs w J K F (Timed_d M w J E K p))
    (extend : ∀ n k r, Entry_d M n k F → Entry_d M k r J → M.MemberSubset r x)
    (fh : M.IsSetFunctionFromTo pairs h w w) (steps : Guide_d M S J R h)
    (trials : Trials_d M w K h A) (enc : CodeRun_d M E K h d)
    (hit : OnSet_d M w A p d) : Meets_d M w S R x := by
  intro i hi
  obtain_dep ⟨n,ha,lt,z,_,nz,dz⟩ := hit i hi
  obtain_dep ⟨hn,m,u,v,nm,nu,mv,fit⟩ := (trials n).mp ha
  obtain_dep ⟨k,hk,nk⟩ := run.fn.2.2 n hn
  obtain_dep ⟨j,mj⟩ := (run.fn.2.1 m).mp (env.fn.input_mem_of_pairMember mv)
  obtain ⟨sub,inside⟩ := run.inside n k nk
  obtain_dep ⟨word,wz,read⟩ := enc n u z nu dz
  obtain_dep ⟨r,hr,kr⟩ := fh.2.2 k hk
  have ku := inside u nu
  have pred : Timed_d M w J E K p n k r := by
    refine ⟨hr,(steps k r kr).1,?_,z,nz,word,wz,read k ku r kr⟩
    intro l y nl ly
    have e := Z.1.eq_of_same_members l m (fun a => (nl a).trans (nm a).symm)
    subst l
    exact env.fn.1.2 m v y mv ly ▸ fit k ku r kr
  have eq := run.follow n m k j nm nk mj r pred
  subst j
  obtain_dep ⟨s,rs⟩ := (plan.1.2.1 r).mp hr
  obtain_dep ⟨t,ht,it,ts⟩ := (steps k r kr).2 s rs i (sub i lt)
  exact ⟨t,ht,it,fun a ha => extend m r s mj rs a (ts a ha)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
