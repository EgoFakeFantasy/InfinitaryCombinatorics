import Formalizations.UniversalNull.ClosedDescent
import Formalizations.UniversalNull.PositiveSection
import Formalizations.UniversalNull.RowOpens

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
open Samples
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
local_alias "sees" => HoldsRow M D V b t
variable (lift : Descends M D V b t U C f H)
variable (fr : ForcedRows_d M D V b U T g C S f t)
variable (hd : M.mem d U) (high : ∀ u, M.mem u U → ent u d T)
    (hc : M.mem c C) (roof : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M U T B O z) (alg : BooleanZF.Cba_d pairs B O z)
    (ro : Regular_d M C S A R z) (big : BooleanZF.Cba_d pairs A R z)
    (pos : ∀ i, M.mem i X ↔ M.mem i B ∧ i ≠ z)
    (raw : ∀ a, M.mem a W ↔ M.mem a A ∧ a ≠ z)

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate RowLift_d / rowLift_m (U T d C S c B O A R z H F Q t L Y X W p I)
    in M using Q₀,L₀,L₀.1 :=
  ⟪closedRows_sat_l(U,T,C,S,H) ∧ sampleImage_sat_l(U,T,d,C,S,c,B,O,A,R,z,H,F,Q,t,L,Y) ∧
    Insertion.projection_sat_l(W,R,X,O,p) ∧ section_sat_l(W,R,X,O,p,I) ∧
    (∀ i a, entry_sat_l(i,a,I) ↔ i ∈ X ∧ entry_sat_l(i,a,L)) ∧
    ∀ u x i a j, rpr_sat_l(U,T,U,u,i) → rpr_sat_l(C,S,C,x,a) → entry_sat_l(a,j,p) →
      ((∃ y, entry_sat_l(y,x,S) ∧ entry_sat_l(u,y,H)) ↔ cmp_sat_l(X,O,X,i,j))⟫
end

include od oc pr hb top ou pg enum onto fr hd high hc roof reg alg ro big pos raw in
theoremₛ row_lift :
    ∃ H F Q r L Y p I, RowDescent_d M D V b t U C f H ∧
      RowLift_d zf U T d C S c B O A R z H F Q r L Y X W p I := by
  obtain_dep ⟨H,ds,rows⟩ := closed_descent Z od oc pr hb top ou pg enum onto fr
  obtain_dep ⟨F,Q,r,L,Y,img⟩ := sample_image Z ou hd high oc hc roof ro big rows.1 enum onto
    (fun _ _ h => (rows.2.1 _ _ h).1) reg alg
  have hom := img.2.2.2.2.2.2.2.1
  obtain_dep ⟨p,I,pg,adj,sec,col⟩ :=
    positive_section Z alg pos big hom img.2.2.2.2.2.2.2.2.2.1 raw
  refine ⟨H,F,Q,r,L,Y,p,I,ds,rows,img,pg,sec,col,?_⟩
  intro u x i a j ui xa aj
  obtain_dep ⟨V',_,iv⟩ := hom.function.2.2 _ ((reg.1 _).mpr ui.1)
  refine (image_compatible Z enum onto ou hd high oc hc roof ro big rows img ui iv xa).trans ?_
  refine (badj_cmp_l zf alg.toBoolean_d big.toBoolean_d hom.toBh_d ((adj _ _).mp aj).2 iv).trans ?_
  constructor
  · rintro ⟨v,vj,vi⟩
    have hv := (pos _).mpr ⟨vj.1,vj.2.1⟩
    exact ⟨v,⟨hv,proper Z hv,vi⟩,vj.2.2⟩
  rintro ⟨v,vi,vj⟩
  have hv := (pos _).mp vi.1
  exact ⟨v,⟨hv.1,hv.2,vj⟩,vi.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
