import Formalizations.UniversalNull.ProjectionEvent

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
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Section_d / section_m (C S D V f L) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(L,D,C) ∧
    (∀ i p, entry_sat_l(i,p,L) → entry_sat_l(p,i,f)) ∧
    ∀ p i j q, entry_sat_l(p,i,f) → entry_sat_l(j,q,L) →
      (entry_sat_l(p,q,S) ↔ entry_sat_l(i,j,V))⟫

variable (sec : Section_d pairs C S D V f L)

include od pr sec in
theoremₛ section_regular : Reg_map_d M D V D C S C L := by
  refine ⟨fun i hi _ => (sec.1.2.2 _ hi).imp fun _ h => h.2,?_,?_,?_,?_⟩
  · intro i p ip
    have hi := sec.1.input_mem_of_pairMember ip
    have hp := sec.1.output_mem_of_pairMember ip
    exact ⟨hi,proper Z hi,hp,proper Z hp⟩
  · exact fun i j p q ip jq => (sec.2.2 _ _ _ _ (sec.2.1 _ _ ip) jq).mpr
  · rintro i j p q ip jq ⟨r,rp,rq⟩
    obtain_dep ⟨a,ha,ra⟩ := pr.1.2.2 _ rp.1
    exact ⟨a,⟨ha,proper Z ha,(sec.2.2 _ _ _ _ ra ip).mp rp.2.2⟩,(sec.2.2 _ _ _ _ ra jq).mp rq⟩
  intro p hp _ _ _ _ _
  obtain_dep ⟨i,hi,pi⟩ := pr.1.2.2 _ hp
  refine ⟨i,hi,proper Z hi,?_⟩
  intro j q jq ji
  have hj := sec.1.input_mem_of_pairMember jq
  obtain_dep ⟨r,hr,rp,rj⟩ := pr.2.2.2 _ _ pi _ hj ji
  exact ⟨r,⟨hr,proper Z hr,rp⟩,(sec.2.2 _ _ _ _ rj jq).mpr (od.refl _ hj)⟩

include od sec in
theoremₛ section_pull {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ) :
    Pull_generic_d M L Ξ = projected M D V f Ξ := by
  funext i
  apply propext
  constructor
  · rintro ⟨p,ip,gp⟩
    have hi := sec.1.input_mem_of_pairMember ip
    exact ⟨hi,p,i,gp,sec.2.1 _ _ ip,od.refl i hi⟩
  rintro ⟨hi,p,j,gp,pj,ji⟩
  obtain_dep ⟨q,hq,iq⟩ := sec.1.2.2 _ hi
  exact ⟨q,iq,gg.upward _ _ gp hq ((sec.2.2 _ _ _ _ pj iq).mpr ji)⟩

include od pr sec in
theoremₛ section_principal (ix : ent i x L) (px : Rpr_d D V D i X)
    (oy : Ropen_d C S C Y) (pull : Rpull_d C C f X Y) : Rpr_d C S C x Y := by
  have hx := sec.1.output_mem_of_pairMember ix
  refine ⟨oy,(read_pull Z pr pull (sec.2.1 _ _ ix)).mpr px.2.1,?_⟩
  intro W ow xw p py
  have hp := oy.1 _ py
  obtain_dep ⟨j,hj,pj⟩ := pr.1.2.2 _ hp.1
  have jx := (read_pull Z pr pull pj).mp py
  apply ow.2.2 _ hp.1 hp.2
  intro q qp
  obtain_dep ⟨k,hk,qk⟩ := pr.1.2.2 _ qp.1
  obtain_dep ⟨a,ak,ai⟩ := px.dense_l zf od jx k
    ⟨hk,proper Z hk,pr.2.2.1 _ _ _ _ qk pj qp.2.2⟩
  obtain_dep ⟨r,rq,ra⟩ := lift_below Z pr qk ak
  exact ⟨r,rq,ow.2.1 _ _ hx ⟨rq.1,rq.2.1,(sec.2.2 _ _ _ _ ra ix).mpr ai⟩ xw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
