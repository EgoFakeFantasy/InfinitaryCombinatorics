import Formalizations.UniversalNull.FibreOrbit
import Formalizations.UniversalNull.FibreReading

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
open RandomInput Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)

variable {Φ Ψ Λ : M.Domain}
variable (rd : TopReading_d pairs B R C D V z f J Φ)
local_alias "ff" => rd.2.1
local_alias "leB" => rd.2.2.2.2.2.1

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate IdleLifts_d / idleLifts_m (P B R b A T C D V G U Φ) in M using I₀ :=
  ⟪∀ g ∈ G, ∃ k L h, aut_sat_l(B,R,B,k) ∧ entry_sat_l(b,b,k) ∧
    (∀ p ∈ B, ∀ q, entry_sat_l(p,q,g) → entry_sat_l(p,q,k)) ∧
    idleFibre_sat_l(P,B,R,b,A,T,L) ∧ RandomInput.diagonal_sat_l(B,R,C,k,L,D,V,h) ∧
    ∀ u ∈ U, ∀ Y, entry_sat_l(u,Y,Φ) → entry_sat_l(Y,Y,h)⟫

variable (sub : M.MemberSubset U f) (reach : Spread_d M B R E G)
    (lifts : IdleLifts_d pairs P B R b A T C D V G U Φ)
    (answers : ∀ r, M.mem r f → ent r p J → ∀ i, M.mem i w →
      ∃ s, M.mem s f ∧ ent s r J ∧ ∃ n, M.mem n w ∧ Says_d M U J H i n s)

include hw py enum onto ord top names pool step big reg alg rd sub reach lifts answers in
theoremₛ random_replies (hp : M.mem p f) :
    ∃ y, M.mem y B ∧ Transfer_d M w B E f U J H y p := by
  obtain_dep ⟨X,hx,px⟩ := (ff).2.2 _ hp
  obtain_dep ⟨y,l,a,I,hy,hl,cyl,guard⟩ :=
    protect_tube Z hw py enum onto ord names step big reg hx (rd.2.2.1 p X px)
  refine ⟨y,hy,?_⟩
  intro i hi s hs _
  have into r u (ru : ent r u Φ) := (ff).output_mem_of_pairMember ru
  obtain_dep ⟨F,fd,dense,dir,law⟩ := limit_family Z hw alg into big reg H U i
  obtain_dep ⟨Y,yf,q,hq,qs,mq⟩ :=
    majority_below Z hw py enum onto ord top names step big reg fd dense dir hl cyl hs
  obtain_dep ⟨n,hn,lim⟩ := law Y yf
  obtain_dep ⟨x,xe,xb,qx,hit⟩ := reach _ hq
  refine ⟨x,xe,q,hq,((leB) _ hq _ hs).mp qs,((leB) _ hq _ xb).mp qx,n,hn,?_⟩
  intro r hr ry rx
  obtain_dep ⟨g,hg,u,hu,qu,d,dr,du⟩ := hit r hr (((leB) _ hr _ xb).mpr rx)
  obtain_dep ⟨k,L,h,aut,fix,agree,idle,diag,quiet⟩ := lifts g hg
  have sy := limit_fixed Z alg (preserve_bottom Z alg diag.1 diag.2.1) quiet lim
  have mu := (idle_majority Z hw py enum onto ord top names pool step reg idle aut fix
    diag (clopen_tube hl cyl) sy (agree q hq u qu)).mp mq
  have md := witness_down ord hu dr.1 du mu
  have dy := ord.trans d r y dr.1 hr hy dr.2.2 (((leB) _ hr _ hy).mpr ry)
  obtain_dep ⟨c,cx,cy,v,hv,vd,cv⟩ := guard d dr.1 dy Y (fd _ yf) md
  exact bounded_response Z big reg alg rd sub answers hi px hr lim
    ⟨c,cx,cy,v,hv,ord.trans v d r hv dr.1 hr vd dr.2.2,cv⟩

include hw py enum onto ord top names pool step big reg alg rd sub reach lifts in
theoremₛ random_fast (earlier : M.MemberSubset e B) (speed : Fast_d M w B e E J N) :
    Fast_d M w f e U J N := by
  intro H l hl p hp
  by_cases bad : ∃ r, M.mem r f ∧ ent r p J ∧ Failure_d M w f U J H r
  · obtain_dep ⟨r,hr,rp,no⟩ := bad
    exact ⟨r,hr,rp,.inl no⟩
  obtain_dep ⟨y,hy,relay⟩ := random_replies Z hw py enum onto ord top names pool step big reg
    alg rd sub reach lifts (H := H) (by
      intro r hr rp i hi
      apply Classical.byContradiction
      intro no
      exact bad ⟨r,hr,rp,i,hi,fun s hs sr n hn ans => no ⟨s,hs,sr,n,hn,ans⟩⟩) hp
  have tr' (r : M.Domain) (hr : M.mem r f) (x : M.Domain) (hx : M.mem x B)
      (u : M.Domain) (hu : M.mem u e) (rx : ent r x J) (xu : ent x u J) : ent r u J := by
    obtain_dep ⟨a,ha,ra⟩ := (ff).2.2 _ hr
    obtain_dep ⟨b,hb,xb⟩ := (ff).2.2 _ (rd.1 _ hx)
    obtain_dep ⟨c,hc,uc⟩ := (ff).2.2 _ (rd.1 _ (earlier _ hu))
    have law := rd.2.2.2.2.1
    exact (law _ _ _ _ ra uc).mpr (alg.order.trans a b c ha hb hc
      ((law _ _ _ _ ra xb).mp rx) ((law _ _ _ _ xb uc).mp xu))
  obtain_dep ⟨r,hr,rp,yes⟩ := fast_lift Z hw hy speed relay tr' hl
  exact ⟨r,hr,rp,.inr yes⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
