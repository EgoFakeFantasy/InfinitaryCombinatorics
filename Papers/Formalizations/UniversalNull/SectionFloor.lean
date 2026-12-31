import Formalizations.UniversalNull.PositivePresentation
import Formalizations.UniversalNull.AdjointSection

/-! A positive trace on a complete stage has a largest member. This member is fixed by every stage automorphism that preserves the trace. -/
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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (sec : Section_d pairs C S D V f I)
    (oy : Ropen_d C S C y)
    (alg : BooleanZF.Cba_d pairs K L z) (part : PositivePart_d M K L z D V)

include od pr sec oy in
theoremₛ section_preopen :
    ∃ W, Ropen_d D V D W ∧ ∀ p x, ent p x I → (M.mem p W ↔ M.mem x y) := by
  obtainₛ W,cut := ⟪p ∈ D | ∃ x ∈ y, entry_sat_l(p,x,I)⟫
  have read p x (px : ent p x I) : M.mem p W ↔ M.mem x y := by
    refine (cut _).trans ⟨?_,fun h => ⟨sec.1.input_mem_of_pairMember px,x,h,px⟩⟩
    rintro ⟨_,u,hu,pu⟩
    exact sec.1.1.2 _ _ _ pu px ▸ hu
  refine ⟨W,⟨fun p hp => ⟨((cut _).mp hp).1,proper Z ((cut _).mp hp).1⟩,?_,?_⟩,read⟩
  · intro p q _ qp pw
    obtain_dep ⟨_,x,xy,px⟩ := (cut _).mp pw
    obtain_dep ⟨u,hu,qu⟩ := sec.1.2.2 _ qp.1
    exact (read _ _ qu).mpr (oy.2.1 _ _ (oy.1 _ xy).1
      ⟨hu,proper Z hu,(sec.2.2 _ _ _ _ (sec.2.1 _ _ qu) px).mpr qp.2.2⟩ xy)
  intro p hp _ dense
  obtain_dep ⟨x,hx,px⟩ := sec.1.2.2 _ hp
  apply (read _ _ px).mpr
  apply oy.2.2 _ hx (proper Z hx)
  intro u ux
  obtain_dep ⟨i,hi,ui⟩ := pr.1.2.2 _ ux.1
  obtain_dep ⟨q,qi,qw⟩ := dense i ⟨hi,proper Z hi,(sec.2.2 _ _ _ _ ui px).mp ux.2.2⟩
  obtain_dep ⟨t,ht,tu,tq⟩ := pr.2.2.2 _ _ ui _ qi.1 qi.2.2
  obtain_dep ⟨v,hv,qv⟩ := sec.1.2.2 _ qi.1
  have tv := (sec.2.2 _ _ _ _ tq qv).mpr (od.refl _ qi.1)
  exact ⟨t,⟨ht,proper Z ht,tu⟩,oy.2.1 _ _ hv ⟨ht,proper Z ht,tv⟩ ((read _ _ qv).mp qw)⟩

include od pr sec oy alg part in
theoremₛ section_floor (px : ent p x I) (xy : M.mem x y) :
    ∃ q v, ent q v I ∧ M.mem v y ∧ ∀ r u, ent r u I → (M.mem u y ↔ ent r q V) := by
  obtain_dep ⟨W,op,read⟩ := section_preopen Z od pr sec oy
  obtain_dep ⟨q,hq,cut⟩ := represented_part Z alg part op
  obtain ⟨hp,pq⟩ := (cut _).mp ((read _ _ px).mpr xy)
  obtain ⟨pk,np⟩ := (part.1 _).mp hp
  have pos : M.mem q D := (part.1 _).mpr ⟨hq,fun e => np
    (alg.order.antisymm _ _ pk alg.bot_mem (e ▸ pq) (alg.bot_le _ pk))⟩
  obtain_dep ⟨v,_,qv⟩ := sec.1.2.2 _ pos
  refine ⟨q,v,qv,(read _ _ qv).mp ((cut _).mpr ⟨pos,alg.order.refl _ hq⟩),?_⟩
  intro r u ru
  exact (read _ _ ru).symm.trans ((cut _).trans ⟨fun h =>
    (part.2 _ _).mpr ⟨h.1,pos,h.2⟩,fun h => ⟨sec.1.input_mem_of_pairMember ru,((part.2 _ _).mp h).2.2⟩⟩)

include sec alg part in
theoremₛ floor_fixed (qv : ent q v I) (vy : M.mem v y)
    (greatest : ∀ r u, ent r u I → (M.mem u y ↔ ent r q V)) (ag : Aut_d M D V D g)
    (pres : ∀ r s u t, ent r s g → ent r u I → ent s t I → (M.mem u y ↔ M.mem t y)) :
    ent q q g := by
  have hq := sec.1.input_mem_of_pairMember qv
  obtain_dep ⟨r,qr⟩ := ag.total _ hq
  obtain_dep ⟨s,sq⟩ := ag.onto _ hq
  have hr := (ag.domain _ _ qr).2
  obtain_dep ⟨u,_,ru⟩ := sec.1.2.2 _ hr
  obtain_dep ⟨t,_,st⟩ := sec.1.2.2 _ (ag.domain _ _ sq).1
  have rq := (greatest _ _ ru).mp ((pres _ _ _ _ qr qv ru).mp vy)
  have le := (ag.order _ _ _ _ sq qr).mp ((greatest _ _ st).mp ((pres _ _ _ _ sq st qv).mpr vy))
  exact alg.order.antisymm r q ((part.1 _).mp hr).1 ((part.1 _).mp hq).1
    ((part.2 _ _).mp rq).2.2 ((part.2 _ _).mp le).2.2 ▸ qr

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
