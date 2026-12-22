import Formalizations.UniversalNull.MatchSums

/-! A successful comparison on a partitioned clopen set must also
succeed on one part. The parts need not have equal measure. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

theoremₛ words_parts (part : TwoParts_d M X A B) (wx : Words_d M n X U)
    (wa : Words_d M n A I) (wb : Words_d M n B J) : TwoParts_d M U I J := by
  refine ⟨?_,fun x hi hj => part.2 x ((wa x).mp hi).1 ((wb x).mp hj).1⟩
  intro x
  rw [wx x,wa x,wb x,part.1 x]
  exact or_and_right

include hw py in
theoremₛ fits_part (sx : TwoParts_d M X A B) (sy : TwoParts_d M Y C D)
    (a : Clopen_d M w P A) (b : Clopen_d M w P B)
    (c : Clopen_d M w P C) (d : Clopen_d M w P D)
    (fit : Fits_d pairs w X Y) : Fits_d pairs w A C ∨ Fits_d pairs w B D := by
  obtain_dep ⟨n,hn,f,ff,tail⟩ := fit
  obtain_dep ⟨i,hi,da,dc⟩ := common Z hw a c
  obtain_dep ⟨j,hj,db,dd⟩ := common Z hw b d
  obtain_dep ⟨r,hr,ir,jr⟩ := join_nat Z hw hi hj
  obtain_dep ⟨m,hm,rm,nm⟩ := join_nat Z hw hr hn
  have im : M.MemberSubset i m := fun x h => rm x (ir x h)
  have jm : M.MemberSubset j m := fun x h => rm x (jr x h)
  obtain_dep ⟨U,wx⟩ := words Z m X
  obtain_dep ⟨V,wy⟩ := words Z m Y
  obtain_dep ⟨I,wa⟩ := words Z m A
  obtain_dep ⟨J,wb⟩ := words Z m B
  obtain_dep ⟨K,wc⟩ := words Z m C
  obtain_dep ⟨L,wd⟩ := words Z m D
  obtainₛ W,pw := ⟪𝒫(m)⟫
  have fu : fin U := ZF.finite_subset_l pairs zf (small_words Z hw hm pw)
    (fun x h => (pw x).mpr ((wx x).mp h).2)
  exact (sum_alternative Z hw fu (words_parts sx wx wa wb) (words_parts sy wy wc wd)
    (fits_words Z wx wy nm ff tail)).imp
      (fits_of_words Z hw py hm a c (later da im) (later dc im) wa wc)
      (fits_of_words Z hw py hm b d (later db jm) (later dd jm) wb wd)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
