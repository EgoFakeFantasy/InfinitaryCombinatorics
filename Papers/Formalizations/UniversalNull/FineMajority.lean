import Formalizations.UniversalNull.MajoritySide
import Formalizations.UniversalNull.OldMajority
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.OpenPart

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
/-- A positive two-step event has a majority witness on a ground cylinder
at or above any prescribed internal length. -/
theoremₛ fine_majority (hx : M.mem X D) (nz : X ≠ z) (hd : M.mem d w) :
    ∃ q n a U, M.mem q B ∧ M.mem n w ∧ M.MemberSubset d n ∧ M.mem a P ∧
      Tube_d M P n a U ∧ MajorityWitness_d M B R b w X U q := by
  obtain_dep ⟨ord,_,_,_,_,names,_,step,_,_,_,_,_,_,_,reg,_⟩ := stage
  obtain_dep ⟨x,xx⟩ := nonempty_open Z reg nz
  have xc := (((reg.1 _).mp hx).1 _ xx).1
  obtain_dep ⟨p,s,xp,_⟩ := (step.conditions _).mp xc
  obtain_dep ⟨sw,hp,_⟩ := (two_step_mem_l step xp).mp xc
  obtain_dep ⟨Ω,g,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gb := g.upward p b gp step.base hp.2.2
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B s := ⟨W,sw,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have cond := (two_step_fiber_l ord zf g step gb va s').mpr ⟨x,p,s,xc,gp,xp,vs⟩
  have rand := read_full_random Z ord g e hw py names inj all hp.1 gp va vt vp
  have nat := (checked_law Z ez e inj all hw py).1
  have py' := rand.2.1.1
  obtain ⟨meas,pos⟩ := (rand.1 _).mp cond
  obtain_dep ⟨n',hn',dn,a',_,an,dom⟩ := dominant_tube ez nat py' meas pos ((image_member_l e inj all).mpr hd)
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  obtainₛ D',pd := ⟪𝒫(n)⟫
  have same := RandomCode.finite_power Z ez e inj all hw nat ⟨n,hn,CantorMass.refl Z n⟩ pd
  obtain_dep ⟨a,ha,rfl⟩ := (all D' a').mp ((same a').mpr an)
  obtain_dep ⟨I,cyl⟩ := tube Z P n a
  obtain_dep ⟨I',cyl'⟩ := tube ez P' (e n) (e a)
  have ex := expand_tube Z hw py ez e inj all py' hn cyl cyl'
  have maj := (majority_iff ez py' ex).mpr (dom _ cyl').1
  obtain_dep ⟨q,gq,wit⟩ := (witness_in_fiber Z ord step reg g hx e check).mpr
    ⟨s',⟨x,p,s,xx,gp,xp,vs⟩,maj⟩
  have ap := (py a).mpr fun j h => (hw.isOrdinal kp).transitive n hn j ((pd a).mp ha j h)
  exact ⟨q,n,a,I,(g.proper q gq).1,hn,(subset_iff e inj all).mp dn,ap,cyl,wit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
