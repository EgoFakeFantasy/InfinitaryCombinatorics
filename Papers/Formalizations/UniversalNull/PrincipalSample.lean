import Formalizations.UniversalNull.SampleSup

/-! The two presentations of the sample agree on conditions.
The principal regular open of a label maps to its occurrence value. -/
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

theoremₛ principal_sample_value (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (src : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ p, M.mem p T → ent p b R)
    (dst : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M C S B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (small : Regular_d M T R K L z) (dom : ∀ p x, ent p x H → M.mem p T)
    (img : SampleImage_d zf T R b C S c K L B V z H F Q t f Y) (pX : ent p X F)
    {U : M.Domain} (pr : Rpr_d T R T p U) : ent U X f := by
  obtain_dep ⟨occ,ff,read,_,_,name,gn,hom,graph,_⟩ := img
  obtain ⟨hp,cl⟩ := (read p X).mp pX
  obtain ⟨op,pu,min⟩ := pr
  obtain_dep ⟨W,hw,uw⟩ := hom.function.2.2 U ((small.1 U).mpr op)
  have hit := ((graph U W).mp uw).2
  have ox := (reg.1 X).mp (ff.output_mem_of_pairMember pX)
  have ow := (reg.1 W).mp hw
  have minimal : ∀ E, Ropen_d C S C E → M.mem c E → M.MemberSubset C E :=
    fun _ h ce a ha => h.2.1 c a hc ⟨ha,properC ha,high a ha⟩ ce
  have same Ω (gen : Generic_d M C S C Ω) :
      (∃ x, Ω x ∧ M.mem x W) ↔ ∃ x, Ω x ∧ M.mem x X := by
    have g := occurrence_generic Z src hb top dst reg alg occ gen
    have pr := ropen_condition_hit_l zf src hp (properC hp) pu min g
    rw [truth_of_occurrence Z dst hc high dom name gn.1 hit gen,occurrence_hit Z dst cl gen]
    constructor
    · rintro ⟨q,qu,y,gy,qy⟩
      exact (pr.mp ⟨q,⟨(op.1 q qu).1,y,gy,qy⟩,qu⟩).2
    exact fun h => ⟨p,pu,h⟩
  have le := ropen_countable_le_l zf dst enum onto hc (properC hc) hc minimal ow ox
    (fun _ h => (ow.1 _ h).1) (fun Ω gen _ => (same Ω gen).mp)
  have ge := ropen_countable_le_l zf dst enum onto hc (properC hc) hc minimal ox ow
    (fun _ h => (ox.1 _ h).1) (fun Ω gen _ => (same Ω gen).mpr)
  have eq := Z.1.eq_of_same_members W X (fun x => ⟨le x,ge x⟩)
  exact eq ▸ uw

theoremₛ principal_sample (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (src : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ p, M.mem p T → ent p b R)
    (dst : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M C S B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (small : Regular_d M T R K L z) (dom : ∀ p x, ent p x H → M.mem p T)
    (img : SampleImage_d zf T R b C S c K L B V z H F Q t f Y) (pX : ent p X F) :
    M.mem X Y := by
  have hp := img.2.1.input_mem_of_pairMember pX
  obtain_dep ⟨U,pr⟩ := ropen_condition_l zf src hp (properC hp)
  have value := principal_sample_value Z enum onto src hb top dst hc high reg alg small dom img pX pr
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,ran,_⟩ := img
  exact (ran X).mpr ⟨U,value⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
