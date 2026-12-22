import Formalizations.UniversalNull.PointedColours
import Formalizations.UniversalNull.LabelOverlap
import Formalizations.UniversalNull.TwinProjection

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
variable (prep : Prepared pairs w a B R D S)
    (sk : Ground.Level_d pairs a k) (sc : Ground.Level_d pairs k c)
variable (cat : Catalogue pairs a k c B D F L U)

def Combines (I₀ : kpair_convention_l.Interpretation M) (c D R S F L U : M.Domain) : Prop :=
  ∀ s t δ q, M.mem s D → M.mem t D → M.mem δ c → EarlierCopy_d M L U s t δ q →
    ∃ u v I G, M.mem u D ∧ M.mem v D ∧ ent u s S ∧ ent u t S ∧
      TwinProjection_d I₀ s t u v R I G ∧ SerialCopy_d M s R I F

include prep cat sk sc in
theoremₛ catalogue_bounds
    (unique : ∀ s t X b, ent s X U → ent t X U → ent s b L → ent t b L → s = t)
    (combine : Combines pairs c D R S F L U) :
    Ccc_d M pairs k B R B ∧ card B c := by
  obtain_dep ⟨W,E,J,pw,fe,fj,small,read⟩ := pointed_colours Z prep sk cat
  constructor
  · apply petal_chain Z prep.omega prep.inf sk sc.1 pw fe fj small
    rintro p q X Y j px qy pj qj ⟨δ,hδ,i,hi,sub,root⟩
    obtain_dep ⟨s,t,b,r,hs,ht,ps,qt,sx,ty,sb,tb,pr,qr⟩ := read _ _ _ _ _ px qy pj qj
    obtain_dep ⟨u,v,I,G,hu,hv,_,_,tw,serial⟩ :=
      combine t s δ i ht hs hδ ⟨hi,⟨b,tb,sb⟩,X,Y,sx,ty,sub,root⟩
    obtain_dep ⟨p',hp',qp⟩ := tw.1.1.1.2.2 _ qt
    obtain_dep ⟨j,qj,pj⟩ := serial.1 _ _ qp
    obtain rfl := cat.serial.1.2 _ _ _ qr qj
    obtain rfl := cat.distinct _ hs _ _ _ ps hp' pr pj
    obtain_dep ⟨y,hy,qy⟩ := tw.2.1.2.2 _ qt
    have yy := prep.sys.order.refl _ (prep.sys.inside _ hv _ hy).1
    obtain_dep ⟨l,hl,lq,lp,_⟩ := tw.2.2.2.2 _ qt _ qt _ _ _ qp qy qy _ hy yy yy
    have pos := prep.sys.inside _ hu _ hl
    exact ⟨l,⟨pos.1,pos.2,lp⟩,lq⟩
  · apply petal_size Z prep.omega prep.inf sk sc pw fe fj small
    intro p q X j px qx pj qj
    obtain_dep ⟨s,t,b,r,hs,ht,ps,qt,sx,tx,sb,tb,pr,qr⟩ := read _ _ _ _ _ px qx pj qj
    obtain rfl := unique _ _ _ _ sx tx sb tb
    exact cat.distinct _ hs _ _ _ ps qt pr qr

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
