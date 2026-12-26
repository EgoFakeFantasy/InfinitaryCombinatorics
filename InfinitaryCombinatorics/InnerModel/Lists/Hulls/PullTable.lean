import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ExactBoard
import YesMetaZFC.SetTheory.Ideal.ClubPreimage
import InfinitaryCombinatorics.InnerModel.Lists.Short

/-! # Pulling small rows back along an ordinal function

The filter on the preimages is important. Extra entries in the coding
table need not have been clubs, or even subsets of the index ordinal.
原表还可含有任意编码。取原像后只留下该行的短闭无界集。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)
set_predicate PulledEntry / pulledEntry_m (χ f Q ξ D) in M using I :=
  ⟪ShortClub(χ,ξ,D) ∧ ∃ β P, Formula.satisfies_orderedPairMem_iff(ξ,β,f) ∧
    Formula.satisfies_orderedPairMem_iff(β,P,Q) ∧ ∃ B ∈ P, Ev_preimage_d(f,B,D)⟫

set_predicate PulledRow / pulledRow_m (χ f Q ξ R) in M using I :=
  ⟪∀ D, D ∈ R ↔ PulledEntry(χ,f,Q,ξ,D)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {Γ : M.Domain}

theoremₛ pull_table (χ μ f Q : M.Domain) :
    ∃ S F, M.IsSetFunctionFromTo I F μ S ∧
      ∀ ξ R, M.PairMember I ξ R F → PulledRow I χ f Q ξ R := by
  let φ : BinarySchema 3 := ⟨closedₛ pulledRow_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let η := (⟨fun _ => χ,fun _ => χ⟩ : Env M 1).push f |>.push Q
  have read ξ R : φ.denote η ξ R ↔ PulledRow I χ f Q ξ R := readₛ pulledRow_sat_l I Z.1 ..
  haveₛ⟨S,F,fn,pick⟩ := ZFC.collect_choice_l I C φ η μ (by
    intro ξ _
    obtainₛ A, pow := ⟪𝒫(ξ)⟫ via Z
    obtainₛ R, cut := ⟪D ∈ A | PulledEntry(χ,f,Q,ξ,D)⟫ using I
    exact ⟨R,(read ξ R).mpr fun D => (cut D).trans
      ⟨And.right,fun h => ⟨(pow D).mpr h.1.1.1.1,h⟩⟩⟩)
  exact ⟨S,F,fn,fun ξ R e => (read ξ R).mp (pick ξ R e)⟩

theoremₛ PulledRow.small (row : PulledRow I χ f Q ξ R) (oc : M.IsOrdinal χ)
    (fn : M.IsSetFunctionFromTo I f μ μ) (board : ExactOn I w χ μ Γ Q)
    (xm : M.mem ξ μ) : ListRow I χ ξ R := by
  haveₛ⟨_,qf⟩ := board.2.1
  haveₛ⟨β,bm,xb⟩ := fn.2.2 ξ xm
  haveₛ⟨P,_,bp⟩ := qf.2.2 β bm
  refine ⟨ev_preimage_bound_l I Z oc (board.2.2.1 β P bp) (f := f) ?_,
    fun D dr => ((row D).mp dr).1⟩
  intro D dr
  haveₛ⟨_,b,A,e,h,hit⟩ := (row D).mp dr
  obtain rfl := fn.1.2 _ _ _ xb e
  obtain rfl := qf.1.2 _ _ _ bp h
  exact hit

end InfinitaryCombinatorics.DoddJensen.Guessing
