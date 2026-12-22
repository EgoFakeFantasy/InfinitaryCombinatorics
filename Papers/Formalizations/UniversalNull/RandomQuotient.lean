import Formalizations.UniversalNull.RandomFibreState
import Formalizations.UniversalNull.ForcedPanel

/-! Every pointed order forces the actual quotient of its full random
iteration to carry a strictly positive finitely additive probability. The
name for the first generic and both checked sets are fixed in the ground. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

section
variable (M : Structure.{u})
set_predicate ForcedFibre_d / forcedFibre_m (B R b A T t C S) in M :=
  ⟪∃ k l g, check_sat_l(b,C,k) ∧ check_sat_l(b,S,l) ∧ gname_sat_l(B,b,g) ∧
    force_all_anchor_sat_l[⟨randomFibre_m (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest, randomFibre_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩]
      (rowₛ[t,T,A,g,l,k],B,R,B)⟫

set_predicate RandomQuotient_d / randomQuotient_m () bound in M :=
  ⟪∀ B R b, cond_order_sat_l(B,R,B) → b ∈ B → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    (∃ A T t W C S, factorNames_sat_l(B,R,A,T,t) ∧ name_pool_sat_l(B,A,t,W) ∧
      two_step_sat_l(B,R,B,b,A,T,W,C,S) ∧ cond_order_sat_l(C,S,C) ∧ ForcedFibre_d(B,R,b,A,T,t,C,S)) ∧
    ∀ A T t W C S, factorNames_sat_l(B,R,A,T,t) → two_step_sat_l(B,R,B,b,A,T,W,C,S) →
      cond_order_sat_l(C,S,C) → ForcedFibre_d(B,R,b,A,T,t,C,S)⟫
end

include Z in
theoremₛ force_fibre (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) : ForcedFibre_d M B R b A T t C S := by
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf step.base C
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf step.base S
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf step.base
  refine ⟨k,l,g,ck,cl,ng,?_⟩
  intro p hp ne
  let ρ : Env M 6 := ⟨Surface.sp_cons t (Surface.sp_cons T (Surface.sp_cons A
    (Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons k Fin.elim0))))),fun _ => B⟩
  have ns : ∀ i, Name_d M B (ρ.bound i) := Fin.cases names.2.2.1 (Fin.cases names.2.1
    (Fin.cases names.1 (Fin.cases ng.1 (Fin.cases nl (Fin.cases nk (fun i => Fin.elim0 i))))))
  apply forces_countable_l ord zf enum onto (randomFibre_m (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest) (randomFibre_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ ns hp ne
  intro Ω gen gp ξ val
  have gb := gen.upward p b gp step.base (top p hp)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gb
  have ez := preserves_zfc_l ord Z gen
  let N := extension_l M zf B R B Ω
  let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  have read := gname_value_l zf ord gen ng (val 3) ι chk
  obtain_dep ⟨w',hw,random,_⟩ := read_random Z ord names gen hp gp (val 2) (val 1) (val 0)
  obtain_dep ⟨X,F,cut,ox,map,surj⟩ := evaluated_map Z ord gen step gb ι inj all read (val 2)
    chk big (val 1) random.2.2.1
  apply (randomFibre_sat_l pair ez.1 (ZFC.models_zf_l ez) ξ (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest).mpr
  change RandomFibre_d pair (ξ.bound 5) (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ec : ξ.bound 5 = ι C := qval_unique_l (val 5) (chk C k ck)
  have es : ξ.bound 4 = ι S := qval_unique_l (val 4) (chk S l cl)
  rw [ec,es]
  exact pull_random ez hw random cut ox map surj

include Z in
theoremₛ randomQuotient_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    RandomQuotient_d M := by
  intro B R b ord hb top
  obtain_dep ⟨K,H,z,fam,empty,order,src⟩ := ropen_completion_l zf ord
  obtain_dep ⟨A,T,t,W,C,S,_,_,_,_,_,_,na,nt,nh,_,_,_,force,pool,step,big,_⟩ :=
    randomStep_in_model Z B R b K H z ord hb top ⟨fam,empty,order⟩ src
  have names : FactorNames_d M B R A T t := ⟨na,nt,nh,force⟩
  exact ⟨⟨A,T,t,W,C,S,names,pool,step,big,force_fibre Z enum onto ord top names step big⟩,
    fun _ _ _ _ _ _ => force_fibre Z enum onto ord top⟩

def randomQuotient : Sentence := ⟨randomQuotient_m,randomQuotient_m_freeClosed⟩

theoremₛ derives_randomQuotient : Derives ZFC randomQuotient := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (randomQuotient_sat_l N z.1 η).mpr (randomQuotient_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
