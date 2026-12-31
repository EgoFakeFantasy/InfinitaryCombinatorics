import DiagramFunctions
import DiagramAbsolute

/-! Localization codes present the null ideal under inclusion for every divergent width. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
/-- The same predicates as the slalom API, at arbitrary
universe and without choosing any external enumeration. -/
def slots (I : kpair_convention_l.Interpretation M) (w h s : M.Domain) : Prop :=
  M.IsSetRelationOn I s w ∧ WidthCoding.Bounded I w h s

def localSystem (I : kpair_convention_l.Interpretation M) (w h : M.Domain) :=
  WidthCoding.localization I w (slots I w h) (WidthCoding.Captures M w)

theoremₛ slot_space (rect : prod N w w) (h : M.Domain) :
    ∃ B, ∀ s, M.mem s B ↔ slots pairs w h s := by
  obtainₛ Y,py := ⟪𝒫(N)⟫
  obtainₛ B,cut := ⟪s ∈ Y | Rows_d(w,h,s)⟫ using pairs
  exact ⟨B,fun s => (cut s).trans
    (and_congr ((py s).trans (relation_iff Z rect)) (rows_iff Z))⟩

theoremₛ presents_local (hw : M.IsOmega w) (rect : prod N w w) (fh : func h w w) :
    Presents Z localization h N N (localSystem pairs w h) := by
  intro X Y T px py rel
  obtainₛ A,space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨B,ys⟩ := slot_space Z rect h
  obtainₛ f,id' := ⟪idₛ(w)⟫ using pairs
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have zero : slots pairs w h o := by
    refine ⟨(relation_iff Z rect).mp (fun i hi => (empty i hi).elim),fun i hi => ?_⟩
    obtain_dep ⟨k,hk,ik⟩ := fh.2.2 i hi
    exact ⟨k,hk,ik,o,ZF.exists_inclusionInjection zf pairs (fun x hx => (empty x hx).elim),
      fun x _ ⟨t,_,ht⟩ => (empty t ht).elim⟩
  refine padding Z (S₀ := localSystem pairs w h) space ys ⟨f,id'.1.1⟩ ⟨o,zero⟩
    (fun x fx => (px x).mpr (graph_sub Z rect fx))
    (fun s ok => (py s).mpr ((relation_iff Z rect).mpr ok.1)) ?_
  intro x hx s hs
  have r := (relation_iff Z rect).mp ((py s).mp hs)
  refine (rel x hx s hs).trans ((localization_iff Z hw).trans ?_)
  exact ⟨fun hit fx => ⟨⟨r,(rows_iff Z).mp (hit fx).1⟩,(hit fx).2⟩,
    fun hit fx => ⟨(rows_iff Z).mpr (hit fx).1.2,(hit fx).2⟩⟩

theoremₛ local_ideal (hw : M.IsOmega w) (rect : prod N w w) (power : M.IsPowerSetOf P w)
    (fh : func h w w) (grow : WidthCoding.Diverges M w h) :
    Presents Z localization h N N (CantorMass.inclusion pairs w P) := by
  obtain_dep ⟨S,sl⟩ := slot_space Z rect h
  obtain_dep ⟨t,ft,scale⟩ := CantorMass.schedule Z hw
  obtain_dep ⟨U,sl'⟩ := slot_space Z rect t
  have a : (CantorMass.inclusion pairs w P).Reduces (localSystem pairs w h) pairs :=
    CantorMass.to_local Z hw power fh sl (fun _ s => s.2) (fun _ _ m => m)
  have b : (localSystem pairs w h).Reduces (localSystem pairs w t) pairs :=
    WidthCoding.local_reduction Z hw fh ft grow (fun _ _ => Iff.rfl) sl sl'
      (fun _ r bound => ⟨r,bound⟩) (fun _ s => s.2)
  have d : (localSystem pairs w t).Reduces (CantorMass.inclusion pairs w P) pairs :=
    CantorMass.from_local Z hw power ft scale sl' (fun _ r bound => ⟨r,bound⟩) (fun _ _ m => m)
  intro X Y T px py test
  obtain ⟨l,r⟩ := presents_local Z hw rect fh X Y T px py test
  exact ⟨l.trans Z (b.trans Z d),a.trans Z r⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
