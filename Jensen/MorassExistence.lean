import MorassNumberedContinuity
import MorassAssembly

/-! # Simplified (κ,1)-morasses in L

The selected rows and all their comparison maps form one internal
system. The simultaneous row construction then applies in the same
model, including the final row at its Hartogs successor.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Network.system (net : Network Z ω κ θ d T A D G) :
    ∃ B, ComparisonSystem_d κ θ B G := by
  obtain ⟨B,read⟩ := net.widths
  refine ⟨B,net.sources read,?_,net.branch κ,net.terminal⟩
  intro h hk hl
  have br := net.branch h
  have law := net.laws h
  obtain ⟨w,p⟩ := net.width h
  refine ⟨br,law,net.agreement h,w,net.narrow hk p,(read _ hk _).mpr p,?_⟩
  have row : OrdinaryRow_d G h w := by
    refine ⟨p.ord,net.closed h,net.limits h,fun _ m _ => net.cofinal_before p m,?_⟩
    intro y yw co t ty
    obtain ⟨_,b⟩ := p.at_rank yw
    exact net.joint b co ty
  exact row.demand Z hl.1 law br

theoremₛ construct (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) : Exists_d (pairs Z) κ θ := by
  obtain ⟨_,_,_,_,_,net⟩ := network base ht all
  obtain ⟨_,sys⟩ := net.system
  exact sys.complete base ht

theoremₛ statement_models (H : M.Models ZFL) : M.SatisfiesSentence statement := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (statement_iff Z).mpr
  intro ω κ θ hw unc reg ht
  exact construct ⟨js_zfc_l Z vl,hw,unc.2,reg⟩ ht all

theoremₛ statement_derives : Derives ZFL statement :=
  of_models (.zf .extensionality) fun _ => statement_models

theoremₛ statement_in_L_derives : Derives ZF (inL statement) :=
  in_L _ fun _ => statement_models

end InfinitaryCombinatorics.Jensen.Morass
