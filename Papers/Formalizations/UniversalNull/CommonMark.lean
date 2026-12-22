import Formalizations.UniversalNull.CellOff
import Formalizations.UniversalNull.ColumnDigit

/-! A projected generic selects a mark in the common algebra. The bound on a principal open uses the target algebra's own bottom. -/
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

open Samples.Average RandomInput
variable (ord : Cond_order_d M B R B) (reg : Forest.Regular_d M B R K H z)
    (tab : Pricing.Table_d M w Y K T) (real : Realizations Z B R w Y L c G T)
    (od : Cond_order_d M D V D) (dst : Forest.Regular_d M D V A E o)
    (pr : Projection_d pairs D V B R f) (sec : Section_d pairs D V B R f g)
    (proj : ProjectedDigits_d M w T U h f)

include ord reg tab real dst pr sec proj in
theoremₛ common_mark (hx : M.mem x Y) (xy : ent x y h) (hm : M.mem m w) (hk : M.mem k w)
    (mark : Mark_d M U y m k W) (wa : M.mem W A)
    {Ω : M.Domain → Prop} (gs : Generic_d M D V D Ω) (hit : ∃ p, Ω p ∧ M.mem p W) :
    ∃ a X i b, M.mem a w ∧ Mark_d M T x m a X ∧ M.mem X K ∧ M.mem i X ∧
      ent i b g ∧ Ω b ∧ DigitGap_d M a k := by
  have pulled := project_generic Z ord pr gs
  obtain_dep ⟨zz,e,_,_,inj,all,_,law,read⟩ := real _ pulled
  obtain_dep ⟨r,pay⟩ := law.1 _ ((image_member_l e inj all).mpr hx)
  obtain_dep ⟨a',ha',ma⟩ := pay.1.1.2.2 _ ((image_member_l e inj all).mpr hm)
  obtain_dep ⟨a,ha,rfl⟩ := (all w _).mp ha'
  obtain_dep ⟨X,hX,mx,_⟩ := tab _ hx _ hm _ ha
  obtain_dep ⟨i,gi,ix⟩ := (read _ hx _ pay _ hm _ ha _ mx).mpr ma
  obtain_dep ⟨b,ib,gb⟩ := show Pull_generic_d M g Ω i by
    rw [section_pull Z ord sec gs]
    exact gi
  obtain_dep ⟨p,gp,pw⟩ := hit
  obtain_dep ⟨q,gq,qp,qb⟩ := gs.directed _ _ gp gb
  have hq := gs.proper _ gq
  obtain_dep ⟨j,hj,qj⟩ := pr.1.2.2 _ hq.1
  have ji := (sec.2.2 _ _ _ _ qj ib).mp qb
  have op := (reg.1 _).mp hX
  have jx := op.2.1 _ _ (op.1 _ ix).1 ⟨hj,proper Z hj,ji⟩ ix
  have qw := ((dst.1 _).mp wa).2.1 _ _ (gs.proper _ gp).1 ⟨hq.1,hq.2,qp⟩ pw
  exact ⟨a,X,i,b,ha,mx,hX,ix,ib,gb,proj _ _ xy _ hm _ ha _ hk _ _ mx mark ⟨q,qw,j,jx,qj⟩⟩

include Z in
theoremₛ digit_on_principal (src : Cba_d pairs A E o) (part : PositivePart_d M A E o D V)
    (base : Forest.Regular_d M B R K H z)
    (right : Projection_d pairs D V B R f) (sct : Section_d pairs D V B R f g)
    (same : ProjectedDigits_d M w T U h f) (xy : ent x y h)
    (hm : M.mem m w) (ha : M.mem a w) (mark : Mark_d M T x m a X)
    (hk : M.mem X K) (ix : M.mem i X) (ib : ent i b g) (rep : Rpr_d D V D b W) :
    LocalDigit_d M w U y m a W := by
  rintro l hl L ml ⟨p,pl,pw⟩
  have pb := below_principal Z src part (sct.1.output_mem_of_pairMember ib) rep pw
  obtain_dep ⟨j,hj,pj⟩ := right.1.2.2 _ (rep.1.1 _ pw).1
  have ji := (sct.2.2 _ _ _ _ pj ib).mp pb
  have op := (base.1 _).mp hk
  have jx := op.2.1 _ _ (op.1 _ ix).1 ⟨hj,proper Z hj,ji⟩ ix
  exact same _ _ xy _ hm _ ha _ hl _ _ mark ml ⟨p,pl,j,jx,pj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
