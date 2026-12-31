import Formalizations.UniversalNull.MajorityApart
import Formalizations.UniversalNull.MajoritySide
import Formalizations.UniversalNull.DominantCell
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.OpenPart

/-! Opposite regular opens cannot both witness strict majority on the same dyadic cell. -/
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
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)

include hw py onto stage in
theoremₛ witness_apart (hx : M.mem X D) (hy : M.mem Y D)
    (dis : Meet_d pairs D V X Y z) (box : DyadicBox_d M w P U)
    (hp : M.mem p B) (maj : MajorityWitness_d M B R b w X U p) :
    ¬ HasMajority_d M B R b w Y U p := by
  rintro ⟨q,hq,qp,mq⟩
  obtain_dep ⟨ord,hb,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := stage
  obtain_dep ⟨Ω,gen,gq⟩ := internal_generic_l ord enum onto hq (Insertion.proper Z hq)
  have gb := gen.upward _ _ gq hb (top _ hq)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gb
  have ez := preserves_zfc_l ord Z gen
  have nat := (checked_law Z ez ι inj all hw py).1
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have random := read_full_random Z ord gen ι hw py names inj all hb gb va vt vp
  have power := random.2.1.1
  obtain_dep ⟨s',sx,ms⟩ := (witness_in_fiber Z ord step reg gen hx ι chk).mp
    ⟨p,gen.upward _ _ gq hp qp,maj⟩
  obtain_dep ⟨t',ty,mt⟩ := (witness_in_fiber Z ord step reg gen hy ι chk).mp ⟨q,gq,mq⟩
  have hs := fiber_member Z ord step reg gen va gb hx sx
  have ht := fiber_member Z ord step reg gen va gb hy ty
  obtain_dep ⟨x,i,r,xx,gi,xi,vs⟩ := sx
  have op := (reg.1 X).mp hx
  have avoids : AvoidsEvent_d M S Y x := by
    intro y yy yx
    have yb := (((reg.1 Y).mp hy).1 _ yy).1
    have inX := op.2.1 x y (op.1 x xx).1 ⟨yb,Insertion.proper Z yb,yx⟩ xx
    exact reg.2.1 y ((ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d hx hy dis y).mpr ⟨inX,yy⟩)
  have apart := no_fiber_overlap Z ord step big reg gen va vt hy (op.1 x xx).1 xi gi vs avoids ty
  obtainₛ L,cut := ⟪a ∈ s' | a ∈ t'⟫
  obtain_dep ⟨U',ex⟩ := expand ez (ι w) P' (ι U)
  have cu := box_clopen (expand_box Z hw py ez ι inj all power box ex)
  exact mt P' U' power ex (minority_of_disjoint ez nat power cu ((random.1 _).mp hs).1
    (ms P' U' power ex) cut (apart_null ez random hs ht apart cut))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
