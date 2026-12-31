import Formalizations.UniversalNull.FilledTree
import Formalizations.UniversalNull.OpposingSection
import Formalizations.UniversalNull.MassDecision

/-! Below a tagged rectangle, keep the same section name and
strengthen the forest until relative density is decided. -/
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
    (labels : Cond_order_d M K L K)
    (ck : Check_d M b w Q)
    (table : LabelTable_d pairs w P K L B R b A Q C H)

include Z ord in
theoremₛ fill_down (hb : M.mem b B) (hp : M.mem p B) (qp : Below_d M B R B q p)
    (ns : Name_d M B s) (atP : FillAt_d M B R b w k n i r p s) :
    FillAt_d M B R b w k n i r q s := by
  obtain_dep ⟨W,K,N,U,E,cw,ck,cn,cu,ce,force⟩ := atP
  have check {x t} (c : Check_d M b x t) := check_name_l M (check_range_l M zf) hb c
  let ρ : Env M 6 := ⟨Surface.sp_cons W (Surface.sp_cons K (Surface.sp_cons N (Surface.sp_cons U (Surface.sp_cons E (Surface.sp_cons s (Fin.elim0)))))),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases (check cw) (Fin.cases (check ck) (Fin.cases (check cn) (Fin.cases (check cu) (Fin.cases (check ce) (Fin.cases ns (fun i => i.elim0))))))
  exact ⟨W,K,N,U,E,cw,ck,cn,cu,ce,
    (forces_closed_regular_l ord zf filled_m filled_m_freeClosed ρ env).1 p q hp qp force⟩

include Z enum onto hw py sys ord names step big labels ck in
theoremₛ find_opponent (op : Ropen_d C S C Y) (hd : M.mem d K) (hr : M.mem r w)
    (hx : M.mem x C) (tx : LabelRect_d pairs w P L B R b A Q d x)
    (yx : Below_d M C S C y x) (no : AvoidsEvent_d M S Y y) :
    ∃ k, M.mem k w ∧ ∃ n, M.mem n w ∧ ∃ i, ∃ v, M.mem v C ∧ ∃ u s,
      KPair_d M v u s ∧ AvoidsEvent_d M S Y v ∧ FillAt_d M B R b w k n i r u s ∧
      RefinesOn_d M P L k n i u d := by
  obtain_dep ⟨p,s,U,m,xp,cl,cu,rect,tag⟩ := tx
  obtain_dep ⟨q,t₀,yq,hW,hq,_⟩ := (step.conditions y).mp yx.1
  have qp := ((two_step_le_l step yx.1 hx yq xp).mp yx.2.2).1
  obtain_dep ⟨Ω,g,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
  have gb := g.upward q b gq step.base hq.2.2
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B t₀ := ⟨W,hW,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have fact := read_random Z ord names g hq.1 gq va vt vp
  have cond := (two_step_fiber_l ord zf g step gb va s').mpr ⟨y,q,t₀,yx.1,gq,yq,vs⟩
  have tree := inside_below Z ord step ck g hx yq yx gq xp cu rect va vt fact vs cond e check
  have rand := read_full_random Z ord g e hw py names inj all hq.1 gq va vt vp
  obtain_dep ⟨k,n,i,hk,hn,dense,inside⟩ :=
    filled_tree Z ez e inj all hw py rand cond cl tree hr
  obtain_dep ⟨j,gj,hit⟩ := (fill_truth Z ord step.base g e check vs).mpr dense
  obtain_dep ⟨u,gu,uq,uj⟩ := g.directed q j gq gj
  obtain ⟨hu,ne⟩ := g.proper u gu
  obtain_dep ⟨v,vu,vy⟩ := two_step_lift_l ord zf step big names.2.1 yx.1 yq (r := u) ⟨hu,ne,uq⟩
  have up := ord.trans u q p hu hq.1 ((two_step_mem_l step xp).mp hx).2.1.1 uq qp.2.2
  have tags := tagged_refine Z sys hd up tag labels
  refine ⟨k,hk,n,hn,i,v,vy.1,u,t₀,vu,?_,
    fill_down Z ord step.base (g.proper j gj).1 ⟨hu,ne,uj⟩ ns hit,?_⟩
  · intro z hz zv
    exact no z hz (big.trans z v y (op.1 z hz).1 vy.1 yx.1 zv vy.2.2)
  intro a₀ ha ai c uc
  obtain_dep ⟨b₀,hb,ab⟩ := unary_make Z hw py hk a₀
  obtain_dep ⟨l,hl,a₁,ha₁,ab',c',uc',cd⟩ := tags b₀ (inside a₀ ha ai b₀ hb ab)
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py hk hl ha ha₁ ab ab'
  exact (Forest.unique Z ((sys.2.1 u).mp hu).1 uc' uc) ▸ cd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
