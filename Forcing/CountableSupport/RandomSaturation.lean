import RandomBudget

/-! A fixed point of the obstruction operator modulo the null ideal. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomGame
open CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

/-- We build a maximal profile by unions of increasing chains. The
postcondition on each single charge survives taking the union. -/
theoremₛ maximal (hw : M.IsOmega w) (seed : Valid_d pairs w P k D B G W S S) :
    ∃ H, Valid_d pairs w P k D B G W S H ∧
      ∀ K, Valid_d pairs w P k D B G W S K → M.MemberSubset H K → M.MemberSubset K H := by
  obtainₛ Q,pq := ⟪𝒫(W)⟫
  obtainₛ E,cut := ⟪H ∈ Q | valid_sat_l(w,P,k,D,B,G,W,S,H)⟫ using pairs
  have read H : M.mem H E ↔ Valid_d pairs w P k D B G W S H :=
    (cut H).trans ⟨And.right,fun h => ⟨(pq H).mpr h.2.1,h⟩⟩
  suffices h : FiniteCharacter.InnerClosed pairs w W E by
    obtain_dep ⟨H,good,mx⟩ := FiniteCharacter.maximal_of_limits Z hw
      (fun K h => ((read K).mp h).2.1) h
    exact ⟨H,(read H).mp good,fun K h => mx K ((read K).mpr h)⟩
  intro H sub loc
  by_cases some : ∃ t, M.mem t H
  · have stage t (ht : M.mem t H) :
        ∃ K, Valid_d pairs w P k D B G W S K ∧ M.mem t K ∧ M.MemberSubset K H := by
      obtain_dep ⟨U,sing⟩ := KP.exists_singleton kp t
      obtain_dep ⟨o,empty,_⟩ := hw.1.1
      have fu := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
        (a := t) (Y := U) (fun y => (sing y).trans ⟨Or.inr,fun h => h.resolve_left (empty y)⟩)
      obtain_dep ⟨K,hk,uk,kh⟩ := loc U (fun x hx => ((sing x).mp hx).symm ▸ ht)
        fu ⟨t,(sing t).mpr rfl⟩
      exact ⟨K,(read K).mp hk,uk t ((sing t).mpr rfl),kh⟩
    obtain_dep ⟨t,ht⟩ := some
    obtain_dep ⟨K,good,_,kh⟩ := stage t ht
    refine ⟨H,(read H).mpr ⟨fun x h => kh x (good.1 x h),sub,?_,?_⟩,fun _ h => h⟩
    · apply cap_at_limit Z hw
      intro T th ft ne
      obtain_dep ⟨V,hv,tv,_⟩ := loc T th ft ne
      exact ⟨V,tv,((read V).mp hv).2.2.1⟩
    intro p X px
    obtain_dep ⟨v,code,hv⟩ := px
    obtain_dep ⟨V,ok,mem,vh⟩ := stage v hv
    exact extend Z vh (ok.2.2.2 p X ⟨v,code,mem⟩)
  exact ⟨S,(read S).mpr seed,fun t ht => (some ⟨t,ht⟩).elim⟩

/-- Close under *all* supported charges in one step. The least upper
labels of the old profile suffice to check the enlarged cap. -/
theoremₛ saturation (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (board : Board_d M w D G) (rect : prod W D B)
    (seed : Valid_d pairs w P k D B G W S S) :
    ∃ b, Upper_d pairs w P D B S b ∧ (∀ p X, ent p X b → Bound_d pairs w P k X) ∧
      ∀ p C X Y, ent p C G → ent p Y b → Meas_d pairs w P X →
        Blocked_d pairs w P b X C → Almost_d pairs w P X Y := by
  obtain_dep ⟨H,h,mx⟩ := maximal Z hw seed
  obtain_dep ⟨b,u,bd,least⟩ := labels Z hw py alg rect h.2.1 h.2.2.1
  obtainₛ K,cut := ⟪t ∈ W | ∃ p X, kpair_sat_l(t,p,X) ∧
    supported_sat_l(w,P,D,B,G,H,p,X)⟫ using pairs
  have sub : M.MemberSubset K W := fun t ht => ((cut t).mp ht).1
  have hk : M.MemberSubset H K := by
    intro t ht
    obtain_dep ⟨p,_,X,_,tag⟩ := (rect t).mp (h.2.1 t ht)
    exact (cut t).mpr ⟨h.2.1 t ht,p,X,tag,h.2.2.2 p X ⟨t,tag,ht⟩⟩
  have step p X (px : ent p X K) : Supported_d pairs w P D B G H p X := by
    obtain_dep ⟨t,tag,ht⟩ := px
    obtain_dep ⟨_,q,Y,code,post⟩ := (cut t).mp ht
    obtain ⟨rfl,rfl⟩ := pairs.injective tag code
    exact post
  have kh : M.MemberSubset K H := by
    refine mx K ⟨fun t ht => hk t (h.1 t ht),sub,?_,fun p X px => extend Z hk (step p X px)⟩ hk
    apply budget Z hw py alg board rect sub u.1 bd
    intro p X px
    obtain_dep ⟨C,pc,post⟩ := step p X px
    exact ⟨C,pc,post b u⟩
  refine ⟨b,⟨u.1,fun p X Y px => u.2 p X Y (weaken h.1 px)⟩,bd,?_⟩
  intro p C X Y pc py' meas blocked
  have hp := u.1.input_mem_of_pairMember py'
  obtain_dep ⟨t,tag⟩ := pairs.total p X
  apply u.2 p X Y _ py'
  refine ⟨t,tag,kh t ((cut t).mpr ⟨(rect t).mpr ⟨p,hp,X,(alg X).mpr meas,tag⟩,
    p,X,tag,C,pc,?_⟩)⟩
  intro g ug f hf A ha
  have r := ((board p hp).2.1 C pc).2 f hf
  obtain_dep ⟨T,ht,_,_⟩ := risk Z hw py alg u.1 r
  exact almost_trans Z hw py (blocked f hf T ht)
    (risk_mono Z hw py r u.1 ug.1 (least g ug) ht ha)

end RandomGame
end InfinitaryCombinatorics.CountableSupport
