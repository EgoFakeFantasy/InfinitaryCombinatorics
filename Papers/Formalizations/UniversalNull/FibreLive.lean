import Formalizations.UniversalNull.CorrectSquare
import Formalizations.UniversalNull.TwinProjection
import Formalizations.UniversalNull.TraceConditional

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
variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (ro : Regular_d M C S A R z) (big : BooleanZF.Cba_d pairs A R z)
    (emb : Embedding_d pairs C f B T z A R L U)
    {N₁ : Structure.{u}} (e : M.Domain → N₁.Domain) (inj : Function.Injective e)
    {Q' : N₁.Domain} (live : Qread_d e Ω B A R z L Q')

include od pr gen reg alg ro big emb inj live in
theoremₛ live_open (hx : M.mem X A) :
    N₁.mem (e X) Q' ↔ ∃ p, M.mem p X ∧ Accepted M f Ω p := by
  have op := (ro.1 X).mp hx
  obtain_dep ⟨Y,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf emb.1 alg big.toBoolean_d hx
  have test := ropen_hit_iff_all_cmp_l zf od reg.1 reg.2.2 alg.toBoolean_d reg.2.1 gen adj.2.1
  constructor
  · intro h
    obtain_dep ⟨X₀,_,_,eq,compatible⟩ := (live _).mp h
    obtain rfl := inj eq
    obtain_dep ⟨p,gp,py⟩ := test.mpr (by
      intro J hj hit
      obtain_dep ⟨W,_,jw⟩ := emb.1.function.2.2 _ hj
      exact (badj_cmp_l zf alg.toBoolean_d big.toBoolean_d emb.1.toBh_d adj jw).mp
        (compatible _ _ hj hit jw))
    obtain_dep ⟨J,proj,dense⟩ := regular_projection Z od pr op
    have hj := (reg.1 _).mpr proj.1
    obtain_dep ⟨W,hw,jw⟩ := emb.1.function.2.2 _ hj
    have yj : ent Y J T := by
      apply (adj.2.2 _ _ jw).mp
      refine (ro.2.2 _ _).mpr ⟨adj.1,hw,?_⟩
      intro x xx
      obtain_dep ⟨q,_,xq⟩ := pr.1.2.2 _ (op.1 x xx).1
      exact (read_pull Z pr ((emb.2.1 _ _).mp jw).2 xq).mpr (proj.2.1 _ xx _ xq)
    have pj := ((reg.2.2 _ _).mp yj).2.2 p py
    obtainₛ I,cut := ⟪q ∈ D | ∃ x ∈ X₀, entry_sat_l(x,q,f)⟫
    obtain_dep ⟨q,gq,qi⟩ := gen.meets p gp I (by
      intro r rp
      obtain_dep ⟨q,qr,h⟩ := dense _ pj _ rp
      exact ⟨q,qr,(cut _).mpr ⟨qr.1,h⟩⟩)
    obtain_dep ⟨_,x,xx,xq⟩ := (cut _).mp qi
    exact ⟨x,xx,q,xq,gq⟩
  rintro ⟨x,xx,p,xp,gp⟩
  obtain_dep ⟨W,_,yw⟩ := emb.1.function.2.2 _ adj.2.1
  have xw := ((ro.2.2 _ _).mp ((adj.2.2 _ _ yw).mpr (alg.order.refl _ adj.2.1))).2.2 x xx
  have py := (read_pull Z pr ((emb.2.1 _ _).mp yw).2 xp).mp xw
  exact (live _).mpr ⟨X,hx,fun eq => ro.2.1 _ (eq ▸ xx),rfl,fun _ _ hj hit jw =>
    (badj_cmp_l zf alg.toBoolean_d big.toBoolean_d emb.1.toBh_d adj jw).mpr
      (test.mp ⟨p,gp,py⟩ _ hj hit)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
