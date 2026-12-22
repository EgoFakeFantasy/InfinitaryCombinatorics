import Formalizations.UniversalNull.MountForest
import Formalizations.UniversalNull.SamplerDensity

/-! Construction of one sampler for an arbitrary matrix of pairwise distinct names. The diagram hypotheses do not mention the matrix, its names or any measure test. -/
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
    (sk : Ground.Level_d pairs a k) (sc : M.IsCardinalSuccessor pairs c k)
open Forest RandomInput
variable (cat : Catalogue pairs a k c B D F L U)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (bk : Book_d M w P T) (hr : M.mem r w) (sr : M.SuccessorOf r j) (ij : M.mem o j)
    (low : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
open Insertion

include py prep sk sc cat hb top bk hr sr ij low in
theoremₛ assemble_sampler (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (diagram : Assembles Z w P c B R D S F L U) (diff : MatrixApart_d M w c B R H) :
    Installs Z B R D S b H w T j c prep.sys.order := by
  intro d₀ hd₀
  obtain_dep ⟨δ,s,dc,hs,sd,ri,copies⟩ := row_reservoir Z prep sk sc cat hd₀ H
  obtain_dep ⟨_,_,fu⟩ := cat.supports
  obtain_dep ⟨X,_,dx⟩ := fu.2.2 d₀ hd₀
  obtainₛ Y,cut := ⟪x ∈ X | x ∈ δ⟫
  have small := CantorMass.trans Z (inc Z (show M.MemberSubset Y X from
    fun x hx => ((cut _).mp hx).1)) (cat.small _ _ dx)
  obtain_dep ⟨q,i,t,_,id,ht,td,earlier,rj,same⟩ := copies Y (fun _ h => ((cut _).mp h).2) small
  have ic := sc.1.1.transitive _ dc _ id
  have ne : δ ≠ i := (proper Z id).symm
  obtain_dep ⟨u,v,I,G,b₀,d,hu,hv,us,ut,tw,serial,os,hb₀,high,hd,bd,high',mount⟩ :=
    diagram _ _ _ _ hs ht dc earlier
  have fork := petal_fork Z prep low diff dc ic ne ri rj same hs ht enum onto hv hu us ut tw serial hb₀
  obtain_dep ⟨V,rel⟩ := choose_restriction Z v R
  have ov := prep.sys.restricted_order Z hv rel
  have ht' x hx := (rel x d).mpr ⟨hx,hd,high' _ hx⟩
  obtain_dep ⟨A,E,z,N,C,K,x,f,na,nt,nh,values,pre,step,dst,pool,kp',hx,mx,pr,law⟩ :=
    relative_step Z prep.omega ov hd os hb₀ high (fun _ h => ⟨d,bd,ht' _ h⟩)
      enum onto tw.2.1 ht'
  obtain_dep ⟨e,J,Φ,l,he,ed,res,code,hl,splice⟩ :=
    mount fork _ _ _ hd₀ sd ht td earlier _ rel ov _ _ _ _ _ _ _ _ na nt nh values pre step dst
      pool kp' hx mx pr law
  obtain_dep ⟨W,fw,read⟩ := principal_labels Z dst code
  have dense := label_dense Z dst code fw read
  obtain_dep ⟨μ,mark⟩ := mark_relation Z v V d l P s C W e J
  have oe := prep.sys.restricted_order Z he res
  obtain_dep ⟨p,hp,pt⟩ := principal_top Z code fw read hx mx
  obtain_dep ⟨coh,h,vote⟩ := voting_chart Z py ov step dst nt dense oe pre mark values nh hl
    prep hv rel hs ht hu us ut tw low diff dc ic ne ri rj (copy_bits Z same tw.1 serial) enum onto hp pt
  have inserted := splice_votes Z py prep low enum onto dc hs os oe vote coh (splice _ fw read _ mark)
  obtain_dep ⟨g,ng,replay⟩ := reservoir_replay Z py prep sc cat hb top bk hr sr ij low enum onto
    dc copies he res (VotingName.localChart Z oe vote) hl inserted
  exact ⟨e,δ,g,he,ed,dc,ng,replay⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
