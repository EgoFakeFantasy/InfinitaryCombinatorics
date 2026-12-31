import Formalizations.UniversalNull.GenericTube
import Formalizations.UniversalNull.KeyTube
import Formalizations.UniversalNull.SyncFilter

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
variable (ord : Cond_order_d M d V d) (names : FactorNames_d M d V A F t)
    (step : Two_step_d M d V d p A F U C K) (dst : Cond_order_d M C K C)
    (ck : Check_d M p w L) {Ψ : M.Domain → Prop} (gen : Generic_d M C K C Ψ)

open Prefix
include hw py ord names step dst ck gen in
theoremₛ payload_tube (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hk : M.mem k w)
    {N : Structure.{u}} (zn : N.Models ZFC) (ι : M.Domain → N.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N.mem y (ι x) ↔ ∃ a, M.mem a x ∧ ι a = y)
    {x' y' : N.Domain} (code : Unary_d (pairing zn) (ι w) (ι k) x' y')
    (hits : RectangleHits M N ι w P d V p A L Ψ y') (hm : M.mem m w) :
    ∃ x q s Y l a, Ψ x ∧ KPair_d M x q s ∧ Check_d M p Y l ∧ Rect_d M d V A L l q s ∧
      M.mem a P ∧ KeyTube_d pairs w P k m a Y ∧ Agree_d N (ι m) (ι a) x' := by
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 k hk
  obtain_dep ⟨r,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
  have hr := ZF.ordinalAddition_mem_omega zf pairs hw hn hm add
  obtain_dep ⟨x,q,s,Y,l,b,gx,xq,cl,rect,_,tube⟩ := generic_tube Z hw py ord names step dst ck gen enum onto hr
  have hit := hits x q s Y l gx xq (clopen_tube hr tube) cl rect
  obtain_dep ⟨u,hu,a,ha,⟨j,_,sj,au⟩,ag⟩ := payload_approx Z zn ι inj all hw py code hm hit
  have eq := Z.1.eq_of_same_members j n (fun i => (sj i).trans (sn i).symm)
  subst j
  have bu := ((tube _).mp hu).2
  refine ⟨x,q,s,Y,l,a,gx,xq,cl,rect,ha,?_,ag⟩
  intro v
  rw [tube v]
  apply and_congr_right
  intro _
  constructor
  · intro bv
    have uv := link (CantorMass.flip bu) bv
    have sub : M.MemberSubset n r := fun i h =>
      (ZF.ordinalAddition_mem_iff zf pairs ((hw.isOrdinal kp).mem hm) add).mpr (.inl h)
    obtain_dep ⟨z,hz,zv⟩ := strip Z hw py (link au.1 (trim sub uv))
    exact ⟨z,hz,⟨n,hn,sn,zv⟩,(agreement Z hw hn hm add au zv).mpr uv⟩
  rintro ⟨z,_,⟨j,_,sj,zv⟩,az⟩
  have eq := Z.1.eq_of_same_members j n (fun i => (sj i).trans (sn i).symm)
  subst j
  exact link bu ((agreement Z hw hn hm add au zv).mp az)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
