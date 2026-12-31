import Formalizations.UniversalNull.TaggedBranch
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import Formalizations.UniversalNull.OccurrenceName

/-! The trace along the payload equals the generic of the complete
sample embedding. The backward inclusion uses maximality of generics. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable {Ψ : M.Domain → Prop} (gen : Generic_d M C S C Ψ)
local_alias "first" => First_generic_d M D V Ψ
local_alias "E₁" => extension_l M zf D V D (First_generic_d M D V Ψ)
local_alias "E₂" => extension_l M zf C S C Ψ

def RectangleHits (M N : Structure.{u}) (ι : M.Domain → N.Domain)
    (w P D V d A K : M.Domain) (Ψ : M.Domain → Prop) (y : N.Domain) : Prop :=
  ∀ a p s U u, Ψ a → KPair_d M a p s → Clopen_d M w P U → Check_d M d U u →
    Rect_d M D V A K u p s → InTree_d N (ι w) (ι U) y

include Z ord names step dst gen in
theoremₛ first_generic : Generic_d M D V D first :=
  two_step_generic_l ord zf step dst names.2.1 gen

include Z Z' inj all hw py src hb sys ord names step dst gen in
theoremₛ sync_filter (high : ∀ p, M.mem p T → ent p b R)
    (reg : Regular_d M C S B O z) (alg : BooleanZF.Cba_d pairs B O z)
    (table : LabelTable_d pairs w P T R D V d A K C H)
    (occ : Occurrences_d M T R C S H)
    {x' y' : N₁.Domain} (hk : M.mem k w)
    (code : Prefix.Unary_d (pairing Z') (ι w) (ι k) x' y')
    (hits : RectangleHits M N₁ ι w P D V d A K Ψ y') :
    ∀ t, (M.mem t T ∧ ∃ a, Ψ a ∧ ent t a H) ↔ trace M N₁ ι x' w P b T R k first t := by
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have g := first_generic Z ord names step dst gen
  apply compare_generics Z src (occurrence_generic Z src hb high dst reg alg occ gen)
    (branch_generic Z Z' ι inj all hw nat py x' sys hk src hb g)
  rintro t ⟨ht,a,ga,ta⟩
  obtain_dep ⟨_,ha,p,s,U,u,ap,cl,cu,rect,tag⟩ := (table t a).mp ta
  have hp := ((two_step_mem_l step ap).mp ha).2.1.1
  obtain_dep ⟨v,read,vt⟩ := tagged_branch Z Z' ι inj all hw py sys hk code hp tag
    (hits a p s U u ga ap cl cu rect)
  exact ⟨ht,p,v,⟨hp,a,p,s,ga,ap,ord.refl p hp⟩,read,vt⟩

include Z Z' inj all hw py src hb sys ord names step dst gen in
theoremₛ sync_complete (high : ∀ p, M.mem p T → ent p b R)
    (reg : Regular_d M C S B O z) (alg : BooleanZF.Cba_d pairs B O z)
    (table : LabelTable_d pairs w P T R D V d A K C H)
    (occ : Occurrences_d M T R C S H) (ff : fn F T B)
    (read : ∀ p U, ent p U F ↔ M.mem p T ∧ EventClosure_d M C S H p U)
    {x' y' : N₁.Domain} (hk : M.mem k w)
    (code : Prefix.Unary_d (pairing Z') (ι w) (ι k) x' y')
    (hits : RectangleHits M N₁ ι w P D V d A K Ψ y') :
    ∀ t, Pull_generic_d M F (fun Y => M.mem Y B ∧ ∃ a, Ψ a ∧ M.mem a Y) t ↔
      trace M N₁ ι x' w P b T R k first t := by
  intro t
  rw [← sync_filter Z hw py src hb sys ord names step dst Z' ι inj all gen high reg alg
    table occ hk code hits t,← pull_occurrence Z dst ff read gen t]
  exact ⟨fun ⟨Y,y,_,hit⟩ => ⟨Y,y,hit⟩,
    fun ⟨Y,y,hit⟩ => ⟨Y,y,ff.output_mem_of_pairMember y,hit⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
