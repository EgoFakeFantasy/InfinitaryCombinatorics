import Formalizations.UniversalNull.TraceRead
import Formalizations.UniversalNull.FastCommon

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

variable (M : Structure.{u}) in
set_predicate Offer_d / offer_m (d R H α i n b p) in M :=
  ⟪∃ v, layerKey_sat_l(v,α,i,n,b) ∧ present_sat_l(d,R,H,v,p)⟫

section
variable (J₀ : kpair_convention_l.Interpretation M)
set_predicate Paid_d / paid_m (w T e R W) in M using J₀ :=
  ⟪(∀ i ∈ w, ∀ b ∈ T, ∀ p ∈ e, answer_sat_l(W,i,b,p) → cheap_sat_l(w,i,b)) ∧
    ∀ p ∈ e, ∀ i ∈ w, ∀ b ∈ T, ∀ c ∈ T, says_sat_l(e,R,W,i,b,p) →
      says_sat_l(e,R,W,i,c,p) → Formula.satisfies_extensionalEq_iff_eq(b,c)⟫

/-- The second clause allows arbitrary partial inputs. It disappears whenever
the input row actually contains an affordable clopen. -/
set_predicate Ticket_d / ticket_m (w T d e R H W α i n p) in M using J₀ :=
  ⟪(∃ b ∈ T, offer_sat_l(d,R,H,α,i,n,b,p) ∧ says_sat_l(e,R,W,i,b,p)) ∨
    ∀ b ∈ T, cheap_sat_l(w,i,b) → ∀ r ∈ e, entry_sat_l(r,p,R) → ¬ offer_sat_l(d,R,H,α,i,n,b,r)⟫

set_predicate Earns_d / earns_m (w T d e R H W α C) in M using J₀ :=
  ⟪∀ i ∈ w, ∀ n ∈ w, ∀ p ∈ e, answer_sat_l(C,i,n,p) → Ticket_d(w,T,d,e,R,H,W,α,i,n,p)⟫
end

include prep gen full in
theoremₛ redeem (keys : HasKeys M a w T I) (ha : M.mem α a)
    (hd : M.mem d D) (he : M.mem e D) (ed : ent e d S)
    {Y : (target).Domain} (rows : ∀ v, M.mem v I →
      ((target).mem (ι v) Y ↔ ∃ q, (M.mem q d ∧ Ω q) ∧ ent v q H))
    (hi : M.mem i w) (hn : M.mem n w)
    (good : ∃ b, M.mem b T ∧ LayerEntry_d (target) Y (ι α) (ι i) (ι n) (ι b) ∧ Cheap_d pairs w i b)
    (hp : M.mem p e) (gp : Ω p)
    (ticket : Ticket_d pairs w T d e R H W α i n p) :
    ∃ b, M.mem b T ∧ LayerEntry_d (target) Y (ι α) (ι i) (ι n) (ι b) ∧
      ∃ q, (M.mem q e ∧ Ω q) ∧ Answer_d M W i b q := by
  rcases ticket with ⟨b,hb,⟨v,key,q,hq,pq,vq⟩,r,hr,pr,ans⟩ | no
  · have gq := gen.upward p q gp (prep.sys.inside d hd q hq).1 pq
    have gr := gen.upward p r gp (prep.sys.inside e he r hr).1 pr
    exact ⟨b,hb,⟨ι v,(rows v (keys v α i n b ha hi hn hb key)).mpr ⟨q,⟨hq,gq⟩,vq⟩,
      image_key ι full key⟩,r,⟨hr,gr⟩,ans⟩
  obtain_dep ⟨b,hb,⟨u,hu,ku⟩,cost⟩ := good
  obtain_dep ⟨v,kv⟩ := layer_key Z α i n b
  have eq := key_unique ez ku (image_key ι full kv)
  obtain_dep ⟨q,⟨hq,gq⟩,vq⟩ := (rows v (keys v α i n b ha hi hn hb kv)).mp (eq ▸ hu)
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  have hr := gen.proper r gr
  obtain_dep ⟨s,hs,sp,sq⟩ := prep.sys.reflect e d he hd ed p q hp hq ⟨r,⟨hr.1,hr.2,rp⟩,rq⟩
  exact (no b hb cost s hs sp ⟨v,kv,q,hq,sq,vq⟩).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
