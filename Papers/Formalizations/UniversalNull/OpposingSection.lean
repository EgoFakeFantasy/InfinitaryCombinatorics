import Formalizations.UniversalNull.MergeCylinder
import Formalizations.UniversalNull.MatchFill
import Formalizations.UniversalNull.JointMotion

/-! Move a condition outside a fixed event onto a prescribed terminal.
Only its first coordinate is amalgamated. The other terminals remain
unchanged, and previous witnesses persist under strengthening. -/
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

section
variable (M : Structure.{u})
set_predicate AvoidsEvent_d / avoidsEvent_m (S Y x) in M :=
  ⟪∀ y ∈ Y, ¬ entry_sat_l(y,x,S)⟫
set_predicate Opposes_d / opposes_m (B R b C S Y w k n a r p) in M :=
  ⟪∃ x ∈ C, ∃ q s, kpair_sat_l(x,q,s) ∧ entry_sat_l(p,q,R) ∧ AvoidsEvent_d(S,Y,x) ∧
    fillAt_sat_l(B,R,b,w,k,n,a,r,q,s)⟫
set_predicate Opponents_d / opponents_m (w P K L B R b C S Y) in M :=
  ⟪∀ d ∈ K, ∀ r ∈ w, ∃ l ∈ w, ∃ m ∈ w, ∃ c, ∃ x ∈ C, ∃ q s,
    kpair_sat_l(x,q,s) ∧ avoidsEvent_sat_l(S,Y,x) ∧ fillAt_sat_l(B,R,b,w,l,m,c,r,q,s) ∧
    refinesOn_sat_l(P,L,l,m,c,q,d)⟫
end
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
    (labels : Cond_order_d M K L K) (great : ∀ p, M.mem p K → ent p a L)
    (tapes : UnaryBook_d pairs w P F π)
    (group : JointAction_d pairs w P X π B R b A T C D V F G ψ)
    (inv : ∀ h, M.mem h G → ent Y Y h)

include ord step in
theoremₛ opposes_down (hp : M.mem p B) (hq : M.mem q B) (qp : ent q p R)
    (op : Opposes_d M B R b C S Y w k n i r p) : Opposes_d M B R b C S Y w k n i r q := by
  obtain_dep ⟨x,hx,u,s,xu,pu,avoid,dense⟩ := op
  exact ⟨x,hx,u,s,xu,ord.trans q p u hq hp ((two_step_mem_l step xu).mp hx).2.1.1 qp pu,avoid,dense⟩

include enum onto hw py sys ord top names pool step fam labels great tapes group inv reg in
theoremₛ oppose_at (hy : M.mem Y D) (many : Opponents_d M w P K L B R b C S Y)
    (hk : M.mem k w) (hn : M.mem n w) (hr : M.mem r w) (hp : M.mem p B) (hd : M.mem d K)
    (old : ConstantOn_d M P k n i p d) :
    ∃ q, M.mem q B ∧ ent q p R ∧ Opposes_d M B R b C S Y w k n i r q ∧
      ∀ x, M.mem x P → ¬ Agree_d M n i x → ∀ v, Forest.Label_d M p k x v → Forest.Label_d M q k x v := by
  obtain_dep ⟨l,hl,m,hm,c,x,hx,q,s,xq,no,fill,new⟩ := many d hd r hr
  have hq := ((two_step_mem_l step xq).mp hx).2.1.1
  obtain_dep ⟨f,hf,carry,fit⟩ := arrange_cylinder Z hw py sys labels great fam hk hl hn hm hp hq old new
  obtain_dep ⟨h,hh,fh⟩ := group.1.2.2 f hf
  obtain_dep ⟨_,N,_,g,u,j,H,fp,reord,fix,fu,cf,named,diag⟩ := (group.2.2 f h).mp fh
  have op := tapes.2 f u fu
  have motion := spatial_motion Z enum onto ord names named
  obtain_dep ⟨y,hy',xy⟩ := match_forward Z enum onto ord top names pool step reord.1 motion hx
  have tmp := xy
  obtain_dep ⟨_,_,q₀,s₀,q',s',_,xq₀,yq,qq',_⟩ := tmp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xq xq₀
  obtain ⟨_,hq',move⟩ := (reord.2 q q').mp qq'
  obtain_dep ⟨p',hp',pp,pq,keep⟩ := fit q' hq' move
  refine ⟨p',hp',pp,⟨y,hy',q',s',yq,pq,?_,
    match_fill Z enum onto hw py ord top step reord fix fp op cf named names hk hl hn hm
      carry xy xq yq fill⟩,keep⟩
  intro v vy below
  obtain_dep ⟨t',tv⟩ := match_backward Z enum onto ord top names pool step reord.1 motion
    (((reg.1 Y).mp hy).1 v vy).1
  have ty := (((diag.2.2 Y Y).mp (inv h hh)).2.2 t' v tv).mpr vy
  exact no t' ty ((match_order Z enum onto ord names step reord.1 motion tv xy).mpr below)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
