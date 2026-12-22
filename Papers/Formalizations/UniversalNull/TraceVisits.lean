import Formalizations.UniversalNull.TraceMarks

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open RandomInput

include prep gen gb chk full inj py in
theoremₛ deep_visit (hd : M.mem d D) (he : M.mem e D) (ed : ent e d S)
    (eHit : ∃ p, M.mem p e ∧ Ω p) (hv : M.mem v D) (vHit : ∃ p, M.mem p v ∧ Ω p)
    (joint : JointCut_d pairs w a T D R S d e H W v)
    (bk : Book_d M w P T) (keys : HasKeys M a w T I)
    {x Y : (target).Domain} (sub : (target).MemberSubset x (ι w))
    (xrow : ∀ i, M.mem i w → ((target).mem (ι i) x ↔ ∃ p, (M.mem p v ∧ Ω p) ∧ ent i p K))
    (yrow : ∀ t, M.mem t I → ((target).mem (ι t) Y ↔ ∃ p, (M.mem p d ∧ Ω p) ∧ ent t p H))
    (cov : Covered (pairing ez) (ι w) (ι a) (ι T) Y x) (hl : M.mem l w) :
    ∃ α, M.mem α a ∧ ∃ i, M.mem i w ∧ ¬ M.mem i l ∧
      ∃ n, M.mem n w ∧ Reached_d (target) (ι w) (ι T) Y (ι α) (ι i) (ι n) x ∧
      ∃ j, M.mem j w ∧ M.mem n j ∧ ∃ c, M.mem c T ∧
        LayerEntry_d (target) Y (ι α) (ι i) (ι j) (ι c) ∧
          ∃ q, (M.mem q e ∧ Ω q) ∧ Answer_d M W i c q := by
  obtain_dep ⟨f,hf,fe,fv,fHit⟩ := common_stage Z prep gen he eHit hv vHit
  obtain_dep ⟨u,hu,fu,ud,uv,gain⟩ := joint f hf fe fv
  have uHit := prep.sys.earlier_hit Z gen hf fHit hu fu
  obtain_dep ⟨J,xup⟩ := prep.sys.refine_rows Z gen hu uHit hv uv w K
  obtain_dep ⟨L,yup⟩ := prep.sys.refine_rows Z gen hu uHit hd ud I H
  obtain_dep ⟨β,hβ,valid,reach⟩ := cov
  obtain_dep ⟨α,ha,rfl⟩ := (full a β).mp hβ
  obtain_dep ⟨C,earn,fast⟩ := gain α ha
  obtain_dep ⟨F,read⟩ := read_depth Z prep gen gb ι chk full inj hu uHit keys ha sub
    (fun i hi => (xrow i hi).trans (xup i hi)) (fun t ht => (yrow t ht).trans (yup t ht))
  obtain_dep ⟨i,hi,il,n,hn,seen,j,hj,nj,p,⟨hp,gp⟩,ans⟩ :=
    overtake_at Z prep gen hf fHit he hu fu fast (H := F) (by
      intro i hi
      obtain_dep ⟨m,hm,hit⟩ := reach (ι i) ((full w _).mpr ⟨i,hi,rfl⟩)
      obtain_dep ⟨n,hn,rfl⟩ := (full w m).mp hm
      exact ⟨n,hn,(read i n hi hn).mp hit⟩) hl
  refine ⟨α,ha,i,hi,il,n,hn,(read i n hi hn).mpr seen,j,hj,nj,?_⟩
  refine redeem Z prep gen ι full keys ha hd he ed yrow hi hj ?_ hp gp (earn i hi j hj p hp ans)
  obtain_dep ⟨b,hb,entry,cost⟩ := valid (ι i) ((full w _).mpr ⟨i,hi,rfl⟩)
    (ι j) ((full w _).mpr ⟨j,hj,rfl⟩)
  obtain_dep ⟨c,hc,rfl⟩ := (full T b).mp hb
  exact ⟨c,hc,entry,(cheap_iff Z prep.omega py ez ι inj full ((bk c).mp hc).1
    (fun _ _ => image_member_l ι inj full)).mp cost⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
