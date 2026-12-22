import Formalizations.UniversalNull.ProductEvaluation
import Formalizations.UniversalNull.BooleanReading
import Formalizations.UniversalNull.OrbitTiles
import Formalizations.UniversalNull.MovingTiles

/-! Reverse birth over a nontrivial prefix. Project a positive sample to the forest, move only the first coordinate, then use the same Boolean evaluation for the whole product. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open Support
variable {R₁ z₁ Λ Θ J₀ J₁ U₀ U₁ u₂ : M.Domain}
    (op : Cond_order_d M P W P)
    (alg : Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (left : Projection_d pairs C S P W f) (sec : Section_d pairs C S P W f I)
    (qbase : Cba_d pairs A₁ R₁ z₁) (qpos : PositivePart_d M A₁ R₁ z₁ Q N)
    (side : Projection_d pairs Q N P W k) (sct : Section_d pairs Q N P W k K)
    (stage : ProductStage_d pairs P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G)
    (big : Cba_d pairs Y L o) (pos : PositiveCarrier_d pairs Y L o D V b)
    (one : Bh_d pairs A R z Y L o μ) (two : Bh_d pairs A₁ R₁ z₁ Y L o ν)
    (pr : Projection_d pairs D V C S u) (sc : Section_d pairs D V C S u U)
    (col : ∀ x y, ent x y U ↔ M.mem x C ∧ ent x y μ)
    (same : ∀ i x q y, ent i x I → ent i q K → ent x y μ → ent q y ν)
variable (mono : ∀ x y v, ent x v ν → ent y v ν → x = y)
    (act : Action_d pairs A R J U₀) (full : ∀ p, M.mem p C → (M.mem p U₀ ↔ ∃ i, ent i p I))
    (motion : TileAction_d pairs w X T B H j l J h G g J₁ U₁ Λ)
    (eval : Bh_d pairs B H o Y L o t)
    (first : ∀ x y p, ent x y h → ent x p μ → ent y p t)
    (second : ∀ q d v, ent q d g → ent q v ν → ent d v t)
    (test : ∀ q d, ent q d O ↔ M.mem q Q ∧ ent q d ν)

include qpos pos two mono in
theoremₛ second_positive (hq : M.mem q Q) (qp : ent q p ν) : M.mem p D := by
  refine (pos.1.1 _).mpr ⟨two.function.output_mem_of_pairMember qp,?_⟩
  intro eq
  subst p
  exact ((qpos.1 _).mp hq).2 (mono _ _ _ qp two.zero)

include op alg part left sec qbase qpos side sct stage big pos two pr sc col same
    mono act full motion eval first second in
theoremₛ reverse_hits (ha : M.mem a E) :
    ∃ δ, M.mem δ J₁ ∧ ∃ a' v, ent a a' δ ∧ ent a' v t ∧ M.mem v D := by
  obtain_dep ⟨_,_,_,_,opened,⟨_,_,inc,_⟩,⟨_,_,_,_,sb,leg⟩,_,dense,_⟩ := stage
  have ba := opened.2.1
  have pe := opened.2.2.1
  obtain_dep ⟨_,_,_,_,_,action,orbit,fixed,_⟩ := motion
  obtain_dep ⟨x,q,i,y,d,m,xi,qi,xy,qd,old,ma⟩ := dense _ ha
  obtain ⟨hq,qg⟩ := (leg _ _).mp qd
  obtain_dep ⟨p,hp,qp⟩ := two.function.2.2 _ ((qpos.1 _).mp hq).1
  have pd := second_positive Z qpos pos two mono hq qp
  obtain_dep ⟨r,hr,prj⟩ := pr.1.2.2 _ pd
  obtain_dep ⟨s,_,rs⟩ := left.1.2.2 _ hr
  have si := joint_project Z op sec qbase qpos side sct big pos two sc col same
    qi qp pd (big.order.refl _ hp) prj rs
  obtain_dep ⟨γ,hγ,x',xx,c,cr,cx⟩ := orbit_below Z left alg part sec op act full xi rs si
  have hx' := ((part.2 _ _).mp cx).2.1
  obtain_dep ⟨p',hp',pp',pc⟩ := pr.2.2.2 _ _ prj _ cr.1 cr.2.2
  obtain_dep ⟨u',hu',xu⟩ := sc.1.2.2 _ hx'
  have pu := (sc.2.2 _ _ _ _ pc xu).mpr cx
  obtain_dep ⟨y',hy',xy'⟩ := inc.1.1.2.2 _ ((part.1 _).mp hx').1
  obtain_dep ⟨δ,hδ,yy⟩ := (orbit _ _ xy _).mpr ⟨x',⟨γ,hγ,xx⟩,xy'⟩
  obtain_dep ⟨a',ha',aa⟩ := (action.1 _ hδ).1.1.1.2.2 _ ((pe.1 _).mp ha).1
  obtain_dep ⟨n,fresh⟩ := ba.meet _ _ hy' ((pe.1 _).mp (sb.1.output_mem_of_pairMember qd)).1
  have below := move_below_rectangle Z ba action hδ yy (fixed _ _ qd) old ma aa fresh
  obtain_dep ⟨v,hv,av⟩ := eval.function.2.2 _ ha'
  obtain_dep ⟨w',hw',nw⟩ := eval.function.2.2 _ fresh.1
  have test := eval.meet _ _ _ _ _ _ (first _ _ _ xy' ((col _ _).mp xu).2)
    (second _ _ _ qg qp) nw fresh
  obtain ⟨pb,pn⟩ := (pos.1.1 _).mp hp'
  have pw := (test.2 _ pb).mpr ⟨((pos.1.2 _ _).mp pu).2.2,((pos.1.2 _ _).mp pp').2.2⟩
  have pv := big.order.trans _ _ _ pb hw' hv pw
    (eval.mono_l pairs ba.toBoolean_d big.toBoolean_d nw av below)
  exact ⟨δ,hδ,a',v,aa,av,(pos.1.1 _).mpr ⟨hv,fun eq => pn (big.order.antisymm _ _ pb
    big.bot_mem (eq ▸ pv) (big.bot_le _ pb))⟩⟩

include hw op alg part left sec qbase qpos side sct stage big pos one two pr sc col same
    mono act full motion test in
theoremₛ reverse_state (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ t s, Bh_d pairs B H o Y L o t ∧
      (∀ x y p, ent x y h → ent x p μ → ent y p t) ∧
      (∀ q d v, ent q d g → ent q v ν → ent d v t) ∧
      ReadsBoolean_d M w D V b B H o t s L ∧ OrbitState_d M w D V b B H o E J₁ G O s := by
  obtain_dep ⟨t,eval,first,second⟩ := product_evaluation Z op alg part left sec qbase qpos side sct
    stage big pos one two pr sc col same
  have ba := stage.2.2.2.2.1.2.1
  obtain_dep ⟨s,read,_⟩ := boolean_reading Z hw big pos enum onto ba.toBoolean_d eval
  refine ⟨t,s,eval,first,second,read,read.1,?_,?_⟩
  · apply reading_truth pos.1 read
    · intro q d p qd qp
      exact second _ _ _ ((stage.2.2.2.2.2.2.1.2.2.2.2.2 q d).mp qd).2 ((test q p).mp qp).2
    intro q p qp
    exact second_positive Z qpos pos two mono ((test _ _).mp qp).1 ((test _ _).mp qp).2
  intro a ha
  obtain_dep ⟨δ,hδ,a',v,aa,av,hv⟩ := reverse_hits Z op alg part left sec qbase qpos side sct stage
    big pos two pr sc col same mono act full motion eval first second ha
  exact ⟨δ,hδ,a',aa,v,hv,(read.2 _ _ av _ hv).mpr (big.order.refl _ ((pos.1.1 _).mp hv).1)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
