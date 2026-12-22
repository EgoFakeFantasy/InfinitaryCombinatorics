import Formalizations.UniversalNull.MatchMajority
import Formalizations.UniversalNull.MajoritySide

/-! Invariance of the two opposite decisions. A witness consists of
an actual condition in the event and a compatible majority reading. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {r₀ r₁ J₀ : M.Domain}
    (aut : Aut_d M B R B g) (fix : ent b b g)
    (adm : Admissible_d pairs w P h l)
    (cf : Check_d M b h d) (named : NamedSpatial_d M B R A T d H)
    (cu : Clopen_d M w P U) (pre : Pre_d M P h U J)
    (forth : TailMap_d M w J h) (back : TailMap_d M w U l)
local_alias "Ext" => extension_l M zf B R B
variable (hy : M.mem Y D) (invariant : ∀ x y, Match_d M B R C g H x y →
      (M.mem x Y ↔ M.mem y Y))
include Z enum onto ord top step

theoremₛ majority_down (hp : M.mem p B) (hq : M.mem q B) (qp : ent q p R) (ns : Name_d M B s)
    (pos : MajorityAt_d M B R b w U p s) : MajorityAt_d M B R b w U q s := by
  apply majority_at Z enum onto ord step.base top hq ns
  intro Ω gen gq e ch _ _ s' vs
  exact (majority_truth Z ord step.base gen e ch vs).mp ⟨p,gen.upward q p gq hp qp,pos⟩

include hw py names pool reg aut fix adm cf named cu pre forth back hy

theoremₛ witness_between (he : M.mem E D)
    (carried : ∀ x y, Match_d M B R C g H x y → (M.mem x E ↔ M.mem y Y)) (pq : ent p q g) :
    MajorityWitness_d M B R b w E U p ↔ MajorityWitness_d M B R b w Y J q := by
  have motion := spatial_motion Z enum onto ord names named
  obtain ⟨hp,hq⟩ := aut.domain p q pq
  have op := (reg.1 Y).mp hy
  constructor
  · rintro ⟨x,hx,r,_,k,hk,s,xr,pr,pk,read⟩
    have cx := (((reg.1 E).mp he).1 x hx).1
    obtain_dep ⟨y,_,xy⟩ := match_forward Z enum onto ord top names pool step aut motion cx
    have tmp := xy
    obtain_dep ⟨_,_,r',s',m,u,_,xr',ym,rm,_⟩ := tmp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xr xr'
    have qm := (aut.order p r q m pq rm).mp pr
    have ns : Name_d M B s := ⟨W,((two_step_mem_l step xr).mp cx).1,step.closed⟩
    exact ⟨y,(carried x y xy).mp hx,m,(aut.domain r m rm).2,q,hq,u,ym,qm,ord.refl q hq,
      (match_majority Z enum onto hw py ord top names step aut fix adm cf named cu pre forth back
        xy xr ym pq qm).mp (majority_down Z enum onto ord top step hk hp pk ns read)⟩
  rintro ⟨y,hy₀,m,_,k,hk,u,ym,qm,qk,read⟩
  have cy := (op.1 y hy₀).1
  obtain_dep ⟨x,xy⟩ := match_backward Z enum onto ord top names pool step aut motion cy
  have tmp := xy
  obtain_dep ⟨_,_,r,s,m',u',_,xr,ym',rm,_⟩ := tmp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ym ym'
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step ym).mp cy).1,step.closed⟩
  exact ⟨x,(carried x y xy).mpr hy₀,r,(aut.domain r m rm).1,p,hp,s,xr,
    (aut.order p r q m pq rm).mpr qm,ord.refl p hp,
    (match_majority Z enum onto hw py ord top names step aut fix adm cf named cu pre forth back
      xy xr ym pq qm).mpr (majority_down Z enum onto ord top step hk hq qk nu read)⟩

include hw py names pool reg aut fix adm cf named cu pre forth back hy invariant

theoremₛ witness_moves (pq : ent p q g) :
    MajorityWitness_d M B R b w Y U p ↔ MajorityWitness_d M B R b w Y J q :=
  witness_between Z enum onto hw py ord top names pool step reg aut fix adm cf named cu pre
    forth back hy hy invariant pq

theoremₛ side_moves (pq : ent p q g) (side : ForceSide_d M B R b w Y U p i) :
    ForceSide_d M B R b w Y J q i := by
  intro v hv vq
  obtain_dep ⟨u,uv⟩ := aut.onto v hv
  rw [side u (aut.domain u v uv).1 ((aut.order u p v q uv pq).mpr vq)]
  have move {x y} (xy : ent x y g) := witness_moves Z enum onto hw py ord top names pool step reg
    aut fix adm cf named cu pre forth back hy invariant xy
  constructor
  · rintro ⟨x,hx,xu,wit⟩
    obtain_dep ⟨y,xy⟩ := aut.total x hx
    exact ⟨y,(aut.domain x y xy).2,(aut.order x u y v xy uv).mp xu,(move xy).mp wit⟩
  rintro ⟨y,hy',yv,wit⟩
  obtain_dep ⟨x,xy⟩ := aut.onto y hy'
  exact ⟨x,(aut.domain x y xy).1,(aut.order x u y v xy uv).mpr yv,(move xy).mpr wit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
