import Formalizations.UniversalNull.ForestColumns
import Formalizations.UniversalNull.FocusedMoves
import Formalizations.UniversalNull.TailHits

/-! The forest's simultaneous replacement theorem supplies genuine late hits in a full random stage. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Support
variable {S₁ U₁ Γ Γ₁ F₁ G₁ ξ₁ ι π : M.Domain}
    (alg : Cba_d pairs A₁ S₁ z) (pos : PositivePart_d M A₁ S₁ z B R)
    (part : PositivePart_d M D V z I J)
variable (act : fn Γ F₁ G₁) (group : Support.Action_d pairs A₁ S₁ G₁ U₁)

include hw py stage alg pos part act group in
theoremₛ uniform_hits (hq : M.mem q B) (hr : M.mem r B)
    (hm : M.mem m w) (jm : M.mem j m) (sel : Selected_d M P K₀ j Y)
    (src : Sources_d M K₀ j m Y L) (grid : Bits_d M w L O o e)
    (small : fin L) (hN : M.mem N w) (lay : Layout_d M P m N L)
    (ha : M.mem a w) (ja : M.MemberSubset j a) (fd : fn δ L P)
    (tgt : ∀ Q, Near_d pairs P L δ a Q → Targets_d pairs P j L Q)
    (uni : Prefix.Uniform_d pairs w P A₁ S₁ F₁ G₁ Γ q L δ a r)
    (cut : ∀ σ γ, ent σ γ Γ₁ ↔ ent σ γ Γ ∧ OffSelection_d M w P Y σ) :
    ∃ u, M.mem u I ∧ TailHits_d pairs w P D V Φ Ψ I L O o e Γ₁ q u := by
  obtain_dep ⟨ι,inj,col,map,use⟩ := forest_columns Z stage alg pos
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := stage
  obtain_dep ⟨D',V',A',S',z',rand,reg,_,_⟩ := randomBoxes_in_model Z w P hw py
  obtain_dep ⟨H',lk⟩ := clopen_link Z hw py rand reg map
  obtain_dep ⟨G',ψ,_,_,ext,rule⟩ := cylinder_moves Z act col
  obtain_dep ⟨U',_,_,box⟩ := event_value Z hw py rand reg small grid hN lay ha fd
  obtain ⟨qr,_⟩ := (pos.1 _).mp hq
  obtain ⟨ra,nr⟩ := (pos.1 _).mp hr
  obtain_dep ⟨L',i,_,_,u,test,_,qi,_,_,meet,nz,run⟩ :=
    sample_tests Z hw py alg ba col rand reg map lk small grid hN lay ha fd box qr ra nr uni ext
  refine ⟨u,(part.1 _).mpr ⟨meet.1,nz⟩,tail_run_on Z hw py part grid small hN lay rand lk
    test ba map run meet.1 ?_⟩
  intro σ hσ g sg y iy n Q an pat send
  have idle := off_selection Z hw py hm jm sel src (tgt Q pat.1) (fun i hi => an i (ja i hi)) send
  obtain_dep ⟨γ,hγ,sg'⟩ := act.2.2 _ hσ
  obtain_dep ⟨t,p,tp,ti,py'⟩ := ((rule _ _ _ sg' sg).2 i y).mp iy
  have eq := inj.2 t q i ti qi
  subst t
  obtain ⟨bij,order⟩ := group.1 _ hγ
  have aut := preserve_bottom Z alg bij order
  have pb := (pos.1 p).mpr ⟨(aut.domain _ _ tp).2,fun h =>
    ((pos.1 q).mp hq).2 ((aut.zero _ _ tp).mpr h)⟩
  exact ⟨γ,p,(cut _ _).mpr ⟨sg',idle⟩,tp,use _ _ pb py'⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
