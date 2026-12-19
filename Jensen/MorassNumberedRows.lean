import MorassSelectedWidths

/-! # One internal family of numbered rows in L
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NumberedRows_d / numberedRows_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ d ∈ κ, ∃ T A D B, ω ∈ d ∧ Formula.satisfies_isTransitive_iff(T) ∧
      (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) ∧
      SelectedLabels_d(ω,κ,θ,d,A,D) ∧ RowWidth_d(D,κ,θ) ∧
      (∀ h ∈ κ, ∃ w ∈ κ, RowWidth_d(D,h,w) ∧
        ∀ v, rd_entry0_sat_l(h,v,B) ↔ Same_d(v,w)) ∧
      ∀ β ∈ θ, SmallLimit_d(ω,κ,β) → rd_entry0_sat_l(κ,β,D) ∧ Often_d(ω,A,D,κ,β)⟫

def numberedRows : Sentence := ⟨numberedRows_m,numberedRows_m_freeClosed⟩

theoremₛ numberedRows_models (H : M.Models ZFL) : M.SatisfiesSentence numberedRows := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (numberedRows_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  obtain ⟨d,T,A,data⟩ := label_space base ht all
  obtain ⟨D,sel⟩ := data.select
  have ctx : Selection Z ω κ θ d T A D := ⟨data,sel⟩
  obtain ⟨B,b⟩ := ctx.widths
  refine ⟨d,data.dk,T,A,D,B,data.wd,data.arc.tr,fun _ _ _ _ _ => data.arc.read,
    sel,ctx.top_width,?_,fun _ bt sm => ⟨ctx.top_selected bt sm,ctx.top_often bt sm⟩⟩
  intro h hk
  obtain ⟨w,p⟩ := ctx.width h
  refine ⟨w,ctx.narrow hk p,p,?_⟩
  intro v
  rw [b h hk v]
  exact ⟨fun r => r.unique Z p,fun e => e.symm ▸ p⟩

theoremₛ numberedRows_derives : Derives ZFL numberedRows :=
  of_models (.zf .extensionality) fun _ => numberedRows_models

theoremₛ numberedRows_in_L_derives : Derives ZF (inL numberedRows) :=
  in_L _ fun _ => numberedRows_models

end InfinitaryCombinatorics.Jensen.Morass
