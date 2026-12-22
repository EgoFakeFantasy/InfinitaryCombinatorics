import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.SpliceVotes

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable {Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z₈ Z₉ U₀ U₁ D₀ D₁ V₂ W₂ W₃ Λ₀ Ψ₀ Φ₀ Θ : M.Domain}
variable (stage : RandomStage_d pairs w P d O p X Y z A T t₀ N C K c f D V g U L Λ Φ)
    (hu : M.mem u D₀) (ue : ent u e S) (ut : ent u t S)
    (rel : ∀ x y, ent x y O ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
    (copy : M.IsSetBijectionFromTo pairs I s t) (serial : SerialCopy_d M s R I F)
    (big : BooleanZF.Boolean_d pairs A₁ V₁ o)
    (tag : TaggedTop_d pairs u R A₁ V₁ o Θ)
    (nz : ∀ l, M.mem l u → l ≠ B)
    (lift : BooleanZF.Cbh_d pairs D V z A₁ V₁ o G)
    (mono : ∀ x y t, ent x t G → ent y t G → x = y)

section
variable (M : Structure.{u})
set_predicate ShowsBelow_d / showsBelow_m (R V Θ Φ G) in M :=
  ⟪∀ p X Y, entry_sat_l(p,X,Φ) → entry_sat_l(X,Y,G) → ∀ l Z, entry_sat_l(l,Z,Θ) →
    (entry_sat_l(l,p,R) ↔ entry_sat_l(Z,Y,V))⟫
set_predicate ShowsCopy_d / showsCopy_m (R V Θ I Ψ G) in M :=
  ⟪∀ p q, entry_sat_l(p,q,I) → ∀ X Y, entry_sat_l(p,X,Ψ) → entry_sat_l(X,Y,G) →
    ∀ l Z, entry_sat_l(l,Z,Θ) → (entry_sat_l(l,q,R) ↔ entry_sat_l(Z,Y,V))⟫
end

include hw py stage hu ue ut rel copy serial big tag nz lift mono in
theoremₛ stage_splice (hk : M.mem k w)
    (showD : ShowsBelow_d M R V₁ Θ Φ G)
    (support : SampleSupport_d pairs w P μ s R e J k A₁ V₁ o Φ' Ψ' Λ')
    (old : ∀ l U, ent l U Θ → ∀ r, M.mem r e → ent l r R → ∃ X, ent r X Φ' ∧ ent U X V₁)
    (petal : ∀ l U, ent l U Θ → ∀ q q', ent q q' I → ent l q' R → ∃ Y, ent q Y Ψ' ∧ ent U Y V₁)
    (input : ∀ Y U V, ent Y U Λ → ent U V G → ent Y V Λ') :
    SpliceAt pairs w P B R D₀ S F μ s t e J k d := by
  obtain_dep ⟨ord,_,top,_,_,names,_,step,dst,_,hc,high,_,_,proj,ro,alg,_,ev,_,ff,col,_⟩ := stage
  have first : FirstColumn_d M d C D G Θ V₁ R := by
    intro q hq
    obtain_dep ⟨X,hX,qx⟩ := ff.2.2 _ hq
    refine ⟨X,hX,?_,fun y Y Y' xy ly => (showD _ _ _ qx xy _ _ ly).mpr⟩
    intro x hx r xr
    exact ((col _ _ qx).2.2 _ _ ((proj _ _).mpr ⟨hx,r,xr⟩)).1 (ord.refl _ hq)
  exact ⟨I,copy,serial,u,O,p,A,T,t₀,C,K,N,L,hu,ue,ut,rel,top,names,step,dst,ev.1,
    inserted_map Z hw py alg big lift mono tag nz ro hk ev dst hc high step first support copy old petal input⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
