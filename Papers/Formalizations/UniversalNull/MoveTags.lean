import Formalizations.UniversalNull.SampleSup
import Formalizations.UniversalNull.DiagonalRectangle
import Formalizations.UniversalNull.LaneForest
import Formalizations.UniversalNull.KeyRefinement

/-! The tag travels contravariantly on both components. In particular
the all-one input can never be a point of a tagged clopen. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (reord : Reorders_d M w P B R f g) (fixed : ent b b g)
    (op : UnaryAction_d pairs w P f l) (twin : Twin_d pairs w P l r)
    (cf : Check_d M b l d) (named : NamedSpatial_d M B R A T d H)
    (ck : Check_d M b w k)

include hw py op twin in
theoremₛ move_tags (pq : Reindexed_d M w P f p q) (cl : Clopen_d M w P U)
    (pre : Pre_d M P l U Y) :
    Tagged_d pairs w P L p U a ↔ Tagged_d pairs w P L q Y a := by
  constructor
  · intro tag y hy
    obtain_dep ⟨_,x,hx,yx⟩ := (pre y).mp hy
    obtain_dep ⟨j,hj,t,ht,tx,c,pc,ca⟩ := tag x hx
    rcases op.2 y x yx with ⟨_,rfl⟩ | ⟨i,hi,m,hm,u,hu,v,hv,uy,vx,uv⟩
    · exact ((unary_read Z tx).2 hj).elim
    obtain ⟨rfl,rfl⟩ := unary_decode Z hw py hj hm ht hv tx vx
    exact ⟨i,hi,u,hu,uy,c,(pq i hi u hu j hj t ht uv c).mpr pc,ca⟩
  intro tag x hx
  obtain_dep ⟨y,_,xy⟩ := (twin_pre Z twin cl.1 pre x).mp hx |>.2
  have yx := (twin.2.2.1 y x).mpr xy
  obtain_dep ⟨i,hi,u,hu,uy,c,qc,ca⟩ := tag y ((read_pre Z op.1 pre yx).mpr hx)
  rcases op.2 y x yx with ⟨rfl,_⟩ | ⟨j,hj,m,hm,t,ht,v,hv,ty,vx,tv⟩
  · exact ((unary_read Z uy).2 hi).elim
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py hi hj hu ht uy ty
  exact ⟨m,hm,v,hv,vx,c,(pq i hi u hu m hm v hv tv c).mp qc,ca⟩

include enum onto hw py ord top names step reord fixed twin cf named ck in
theoremₛ matched_rectangles (xy : Match_d M B R C g H x y)
    (test : M.Domain → M.Domain → Prop)
    (move : ∀ {p q U Y}, Reindexed_d M w P f p q → Clopen_d M w P U →
      Pre_d M P l U Y → (test p U ↔ test q Y)) :
    (∃ p s U i, KPair_d M x p s ∧ Clopen_d M w P U ∧ Check_d M b U i ∧
      Rect_d M B R A k i p s ∧ test p U) ↔
    (∃ q u Y j, KPair_d M y q u ∧ Clopen_d M w P Y ∧ Check_d M b Y j ∧
      Rect_d M B R A k j q u ∧ test q Y) := by
  have tmp := xy
  obtain_dep ⟨_,_,p,s,q,u,_,xp,yq,pq,_⟩ := tmp
  have idx := ((reord.2 p q).mp pq).2.2
  constructor
  · rintro ⟨p',s',U,i,xp',cl,ci,rect,tag⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp xp'
    obtain_dep ⟨Y,pre⟩ := pre_exists Z P l U
    obtain_dep ⟨j,cj,_⟩ := zf_check_l M zf step.base Y
    have rect' := match_rect Z enum onto ord top names hw py twin cf named ck ci cj cl pre
      step reord.1 fixed xy xp yq
    exact ⟨q,u,Y,j,yq,pre_clopen Z twin.1 twin.2.2.2.1 cl pre,cj,rect'.mp rect,
      (move idx cl pre).mp tag⟩
  rintro ⟨q',u',Y,j,yq',cl',cj,rect,tag⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yq yq'
  obtain_dep ⟨U,back⟩ := pre_exists Z P r Y
  have cl := pre_clopen Z twin.2.1 twin.2.2.2.2 cl' back
  have pre := twin_pre Z (swap_twin Z twin) cl'.1 back
  obtain_dep ⟨i,ci,_⟩ := zf_check_l M zf step.base U
  have rect' := match_rect Z enum onto ord top names hw py twin cf named ck ci cj cl pre
    step reord.1 fixed xy xp yq
  exact ⟨p,s,U,i,xp,cl,ci,rect'.mpr rect,(move idx cl pre).mpr tag⟩

include enum onto hw py ord top names step reord fixed op twin cf named ck in
theoremₛ move_label_rect (xy : Match_d M B R C g H x y) :
    LabelRect_d pairs w P L B R b A k a x ↔ LabelRect_d pairs w P L B R b A k a y := by
  exact matched_rectangles Z enum onto hw py ord top names step reord fixed twin cf named ck xy
    (fun p U => Tagged_d pairs w P L p U a)
    (fun {_ _ _ _} idx cl pre => move_tags Z hw py op twin idx cl pre)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
