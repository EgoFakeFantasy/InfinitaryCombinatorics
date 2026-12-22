import Formalizations.UniversalNull.StarProjection
import Formalizations.UniversalNull.TrackedPoint
import Formalizations.UniversalNull.FibrePoint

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
open Forest RandomInput
variable (prep : Prepared pairs w a B R D S)
    (he : M.mem e D) (rel : ∀ x y, ent x y J ↔ M.mem x e ∧ M.mem y e ∧ ent x y R)
    (chart : LocalChart Z e J w h (prep.sys.restricted_order Z he rel))
    (cont : Continues Z B R b e w h f prep.sys.order)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R) (nf : Name_d M B f)
    (hk : M.mem k w) (bk : Book_d M w P T)
    (hj : M.mem j w) (hr : M.mem r w) (sr : M.SuccessorOf r j) (ij : M.mem o j)
    (low : ∀ i, M.mem i δ → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))

include py prep he rel chart cont hb top nf hk bk hr sr ij low in
theoremₛ replay_at (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hd : M.mem d D) (atD : ∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
    (hi : M.mem i δ) (hs : M.mem s D) (read : ReadsIndex_d M w B R H s i)
    (hu : M.mem u D) (ue : ent u e S) (us : ent u s S)
    (high : ∀ q, M.mem q d → ent q p V) (names : FactorNames_d M d V A F t)
    (step : Two_step_d M d V d p A F U C K) (dst : Cond_order_d M C K C)
    (ck : Check_d M p w L) (reg : Reg_map_d M C K C u R B G)
    (funG : ∀ x y z, ent x y G → ent x z G → y = z)
    (proj : ∀ x y q l, ent x y G → KPair_d M x q l → ent y q R)
    (tracked : Tracks_d pairs w P H i s R u e J h k d V p A L C G)
    {Γ : M.Domain → Prop} (g₀ : Generic_d M d R B Γ) (flags : Flags pairs w T j W Γ) :
    RealizeTest Z B R b d H δ f w T W Γ := by
  have gmid := prep.sys.isolate Z hd atD g₀
  have ord := prep.sys.restricted_order Z hd atD
  obtain_dep ⟨q,gq⟩ := gmid.inhabited
  have gp := gmid.upward q p gq step.base (high _ (gmid.proper _ gq).1)
  have jr := (sr j).mpr (.inr fun _ => Iff.rfl)

  obtain_dep ⟨Ψ,starGen,first,point⟩ := fibre_point Z prep.omega py ord gmid gp names step dst
    bk sr flags ij jr hr hk enum onto ck
  obtain_dep ⟨Ω,gen,hit,same⟩ := prep.sys.extend_at Z hu dst reg starGen enum onto
  obtain_dep ⟨v,gv⟩ := gen.inhabited
  have gb := gen.upward v b gv hb (top _ (gen.proper _ gv).1)
  obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l prep.sys.order zf gen gb
  obtain_dep ⟨j',σ,one,all,iso,si,sf,fixed⟩ :=
    prep.sys.star_extension Z hu dst reg starGen gen same gb ι chk funG
  have old := star_projects Z prep.sys hu reg starGen gen same hd atD gmid first proj
  have zn := preserves_zfc_l dst Z starGen
  obtain_dep ⟨P',py'⟩ := ZF.exists_powerSet (ZFC.models_zf_l zn) (j' w)
  obtain_dep ⟨x',y',hx,_,code,hits,avoid⟩ := point zn j' iso _ py'
  exact tracked_point Z py prep gen gb ι chk full inj he rel chart cont hu hit ue hs us read
    (low _ hi) ord names step dst ck starGen reg same tracked enum onto hk hi nf old
    j' one all σ si sf fixed ((py' _).mp hx) code hits avoid

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
