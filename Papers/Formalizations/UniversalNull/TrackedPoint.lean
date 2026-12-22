import Formalizations.UniversalNull.TrackedBit
import Formalizations.UniversalNull.ChartWindows
import Formalizations.UniversalNull.TestReplay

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
open Forest RandomInput
variable (he : M.mem e D) (rel : ∀ x y, ent x y J ↔ M.mem x e ∧ M.mem y e ∧ ent x y R)
    (chart : LocalChart Z e J w h (prep.sys.restricted_order Z he rel))
    (cont : Continues Z B R b e w h f prep.sys.order)
variable (hu : M.mem u D) (hit : ∃ x, M.mem x u ∧ Ω x) (ue : ent u e S)
    (hs : M.mem s D) (us : ent u s S) (read : ReadsIndex_d M w B R H s i)
    (down : ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
    (ord : Cond_order_d M d V d) (names : FactorNames_d M d V A F t)
    (step : Two_step_d M d V d p A F U C K) (dst : Cond_order_d M C K C)
    (ck : Check_d M p w L) {Ψ : M.Domain → Prop} (starGen : Generic_d M C K C Ψ)
    (reg : Reg_map_d M C K C u R B G) (same : ∀ x y, ent x y G → (Ψ x ↔ Ω y))
    (tracked : Tracks_d pairs w P H i s R u e J h k d V p A L C G)
local_alias "Star" => extension_l M zf C K C Ψ
local_alias "zStar" => preserves_zfc_l dst Z starGen

include prep py gen gb chk full inj he rel chart cont hu hit ue hs us read down
    ord names step dst ck starGen reg same tracked in
theoremₛ tracked_point (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hk : M.mem k w) (hi : M.mem i δ) (nf : Name_d M B f)
    {Γ : M.Domain → Prop} (old : ∀ q, M.mem q d → (Ω q ↔ Γ q))
    (j : M.Domain → (Star).Domain) (one : Function.Injective j)
    (all : ∀ x y, (Star).mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y)
    (σ : (Star).Domain → (target).Domain) (si : Function.Injective σ)
    (sf : ∀ x y, (target).mem y (σ x) ↔ ∃ a, (Star).mem a x ∧ σ a = y)
    (fixed : ∀ a, σ (j a) = ι a)
    {x' y' : (Star).Domain} (hx : (Star).MemberSubset x' (j w))
    (code : Prefix.Unary_d (pairing zStar) (j w) (j k) x' y')
    (rects : RectangleHits M (Star) j w P d V p A L Ψ y')
    (avoid : ∀ a, M.mem a T → Flag M W Γ a → ¬ InTree_d (Star) (j w) (j a) x') :
    RealizeTest Z B R b d H δ f w T W Γ := by
  obtain_dep ⟨F',vf⟩ := name_value_l (R := R) (z := B) (U := Ω) nf
  have sm := (subset_iff σ si sf).mpr hx
  rw [fixed w] at sm
  obtain_dep ⟨z',xz,sub,win⟩ := chart_windows Z prep gen gb ι chk he rel chart cont
    (prep.sys.earlier_hit Z gen hu hit he ue) vf sm
  refine ⟨Ω,gen,gb,old,ι,chk,full,inj,F',vf,i,hi,σ x',z',xz,?_,sub,?_⟩
  · intro a ha yes bad
    rw [← fixed w,← fixed a] at bad
    exact avoid _ ha yes ((image_tree σ si sf).mp bad)
  intro n hn
  obtain_dep ⟨l,hl,pin⟩ := win n hn
  obtain_dep ⟨x,q,r,Y,m,a,gx,xq,cm,rect,ha,tube,ag⟩ :=
    payload_tube Z prep.omega py ord names step dst ck starGen enum onto hk zStar j one all code rects hl
  have ag' := (old_agree σ si sf).mpr ag
  rw [fixed l,fixed a] at ag'
  obtain_dep ⟨c,z,v,hc,hz,gz,val,bit⟩ := pin _ ag'
  have hx := starGen.proper _ gx
  obtain_dep ⟨y,xy⟩ := reg.total _ hx.1 hx.2
  have row := tracked n hn l hl a ha c hc z hz v val x hx.1 y xy ⟨q,r,Y,m,xq,cm,rect,tube⟩
  exact bit.trans (tracked_bit Z prep gen he hu hit ue hs us read down hn hz gz
    (reg.domain _ _ xy).2.2.1 ((same _ _ xy).mp gx) row).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
