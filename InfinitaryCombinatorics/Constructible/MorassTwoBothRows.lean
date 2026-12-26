import MorassTwoLargeAtlasLaw
import InfinitaryCombinatorics.Constructible.MorassTwoDerives

/-! # Filling both terminal levels in the same model

First add the lower row using the internal chain. The original
atlas still works over this extension, so the native last-row
construction applies to it without changing any proper upper row.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ LargeAtlas_d.complete (a : LargeAtlas_d (pairs Z) κ θ D U V Q)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) :
    ∃ E A T F, Append_d D θ E μ A ∧ Append_d U κ T θ F ∧ System_d (pairs Z) κ θ μ E T := by
  obtain ⟨E,A,l,s,n,p⟩ := a.append_lower base ht hu
  obtain ⟨_,h,d⟩ := s.1
  obtain ⟨T,F,u,t⟩ := p.fill base ht h d
  exact ⟨E,A,T,F,l,u,s,n,t⟩

theoremₛ large_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) :
    (∃ D U V Q, LargeAtlas_d (pairs Z) κ θ D U V Q) ↔ ExistsTwo_d (pairs Z) κ θ μ := by
  constructor
  · rintro ⟨_,_,_,_,a⟩
    obtain ⟨E,_,T,_,_,_,sys⟩ := a.complete base ht hu
    exact ⟨E,T,sys⟩
  rintro ⟨D,U,s⟩
  exact ⟨D,U,s.large_atlas base ht hu⟩

theoremₛ bothRows_models (h : M.Models ZFC) : M.SatisfiesSentence bothRows := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoBothRows_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ D U V Q hw wk r ht hu a
  exact a.complete ⟨h,hw,wk,r⟩ ht hu

theoremₛ bothRows_derives : Derives ZFC bothRows :=
  of_models (.zf .extensionality) fun _ => bothRows_models

theoremₛ bothRows_in_L_derives : Derives ZF (inL bothRows) :=
  in_L _ fun _ h => bothRows_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ largeCriterion_models (h : M.Models ZFC) : M.SatisfiesSentence largeCriterion := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoLargeCriterion_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ hw wk r ht hu
  exact large_iff ⟨h,hw,wk,r⟩ ht hu

theoremₛ largeCriterion_derives : Derives ZFC largeCriterion :=
  of_models (.zf .extensionality) fun _ => largeCriterion_models

theoremₛ largeCriterion_in_L_derives : Derives ZF (inL largeCriterion) :=
  in_L _ fun _ h => largeCriterion_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ large_iff_statement (h : M.Models ZFC) :
    M.SatisfiesSentence largeStatement ↔ M.SatisfiesSentence statement := by
  let Z := ZFC.models_zf_l h
  rw [largeStatement_iff Z,statement_iff Z]
  constructor
  · intro p ω κ θ μ hw unc reg ht hu
    exact (large_iff ⟨h,hw,unc.2,reg⟩ ht hu).mp (p _ _ _ hw unc.2 reg ht)
  intro p ω κ θ hw wk reg ht
  obtain ⟨_,hu⟩ := ZF.exists_hartogsNumber Z (pairs Z) θ
  exact (large_iff ⟨h,hw,wk,reg⟩ ht hu).mpr (p _ _ _ _ hw ⟨reg.isCardinal,wk⟩ reg ht hu)

theoremₛ large_in_L_iff (Z : M.Models ZF) :
    M.SatisfiesSentence (inL largeStatement) ↔ M.SatisfiesSentence (inL statement) := by
  rw [rel_iff Z,rel_iff Z]
  have h := l_model_zfl_l Z
  exact large_iff_statement (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ large_in_L_derives_iff :
    Derives ZF (inL largeStatement) ↔ Derives ZF (inL statement) :=
  ⟨fun d => of_models .extensionality fun _ h =>
    (large_in_L_iff h).mp (FirstOrderSemantics.sound_l h d),
   fun d => of_models .extensionality fun _ h =>
    (large_in_L_iff h).mpr (FirstOrderSemantics.sound_l h d)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
