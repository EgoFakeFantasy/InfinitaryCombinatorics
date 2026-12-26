import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Block
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermBuild
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # Cardinality of a graded hull inside a larger level

Number the successful terms just on the generated subset. The subset
need not itself be a Jensen level, nor need its numbering be internal
to the level where the operation is evaluated.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}

theoremₛ hull_size (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (low : M.MemberSubset w χ) (cx : M.MemberSubset χ X)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (fn : M.IsSetFunctionFromTo I F X X)
    (small : ∀ i, M.mem i s → M.mem i χ ∨ i = χ)
    (hull : Ra_thull_d X F s p q U) : M.CardinalLessOrEqual I U χ := by
  have refl : M.CardinalLessOrEqual I χ χ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  obtainₛ Q,sq := ⟪χ × χ⟫ using I via Z
  haveₛ⟨h,inj⟩ := ZF.infinite_product_l I Z hw inf refl refl sq
  have pair : Ra_pairing_d k χ Q h := ⟨sq,inj⟩
  have ux := hull.2.2.2.1.1
  haveₛ⟨d,dx,pack⟩ := cl.pair_l k (ux _ hull.2.1) (ux _ hull.2.2.1)
  haveₛ⟨S,read,rud,op,start⟩ := ra_term_set_l Z hw low cx cl pair tr F d
  obtain ⟨ps,qs⟩ := rud.unpair_l k (start dx (.inr (.inr rfl))) pack
  have closed : Ra_tclosed_d X F S := ⟨fun _ a => ((read _).mp a).1,rud,
    fun _ a _ e => op _ a _ (fn.output_mem_of_pairMember e) e⟩
  have us := hull.2.2.2.2 S (fun i is' => start (ux _ (hull.1 _ is'))
    ((small _ is').imp_right Or.inl)) ps qs closed
  let φ : BinarySchema 6 := ⟨closedₛ set! (i x χ F d Q h X) ⟪⌜ra_term_m⌝ₚ(χ,F,d,Q,h,X,i,x)⟫⟩
  let ρ : Env M 6 := ⟨fun i => [χ,F,d,Q,h,X].get i,fun _ => X⟩
  have sat x i : φ.denote ρ x i ↔ Ra_term_d χ F d Q h X i x := readₛ ra_term_sat_l k ..
  haveₛ⟨f,hf,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := U) (Y := χ) (by
    intro x xu
    haveₛ⟨_,i,t⟩ := (read _).mp (us _ xu)
    exact ⟨i,t.1,(sat ..).mpr t⟩)
  exact ⟨f,hf,fun x y i xi yi => ((sat x i).mp (sel x i xi)).unique_l Z pair fn.1
    ((sat y i).mp (sel y i yi))⟩

theoremₛ countable_hull (hw : M.IsOmega w) (wx : M.MemberSubset w X)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (fn : M.IsSetFunctionFromTo I F X X)
    (empty : ∀ i, ¬ M.mem i s) (hull : Ra_thull_d X F s p q U) : M.CardinalLessOrEqual I U w :=
  hull_size C hw ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
    (fun _ h => h) wx tr cl fn (fun i h => (empty i h).elim) hull

end InfinitaryCombinatorics.DoddJensen.Guessing
