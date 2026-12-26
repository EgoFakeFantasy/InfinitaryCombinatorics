import MorassTwoPivot
import MorassTwoLongTowers

/-! # First movements and extensions of arbitrary towers

The pivot theorem holds for any upper stages over a lower diagram.
The application to the prescribed recursion removes the separate
supply of left branches from the hypotheses on the given tower.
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


set_predicate Pivots_d / morassTwoPivots_m (D U H) in M :=
  ⟪∀ k ∈ H, ∀ i ∈ k, ∀ a A f, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) →
    UniquePivot_d(D,a,f)⟫

set_predicate PivotLaw_d / morassTwoPivotLaw_m () in M :=
  ⟪∀ D N U H, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) →
    Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → NarrowLevels_d(U,H,N) →
    Pivots_d(D,U,H)⟫

def pivotLaw : Sentence := ⟨morassTwoPivotLaw_m,morassTwoPivotLaw_m_freeClosed⟩

theoremₛ pivotLaw_models (Z : M.Models ZF) : M.SatisfiesSentence pivotLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoPivotLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U H o d h s b
  have ctx : UpperDiagram Z D N U H := ⟨⟨o,d⟩,h,s,b⟩
  exact fun _ kh _ _ _ _ _ => ctx.unique_pivot kh

theoremₛ pivotLaw_derives : Derives ZF pivotLaw :=
  of_models .extensionality fun _ => pivotLaw_models

theoremₛ pivotLaw_in_L_derives : Derives ZF (inL pivotLaw) :=
  in_L _ fun _ h => pivotLaw_models (lZF h)

theoremₛ Tower_d.upper (t : Tower_d (pairs Z) κ D N U H j a)
    (ok : M.IsOrdinal κ) : UpperDiagram Z D N U H := by
  obtain ⟨ak,na,d,_,oh,_,s,_,b,_⟩ := t
  exact ⟨⟨KP.successor_isOrdinal (ZF.modelsKP Z) (ok.mem ak) na,d⟩,oh,s,b⟩

theoremₛ Tower_d.at_index (t : Tower_d (pairs Z) κ D N U H j a) (ok : M.IsOrdinal κ) :
    TowerAt_d (pairs Z) κ D U j := ⟨N,H,a,t,(t.upper ok).spans⟩

theoremₛ Tower_d.extend_all (t : Tower_d (pairs Z) κ D N U H j a)
    (base : Base Z ω κ) (P : M.Domain) :
    ∃ E T, TowerExtension_d (pairs Z) κ P D U j E T :=
  (t.at_index base.ord).extend base P

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ExtendAllLaw_d / morassTwoExtendAllLaw_m () in M using I :=
  ⟪∀ ω κ D N U H j a P, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Tower_d(κ,D,N,U,H,j,a) →
    ∃ E T, TowerExtension_d(κ,P,D,U,j,E,T)⟫

def extendAll : Sentence := ⟨morassTwoExtendAllLaw_m,morassTwoExtendAllLaw_m_freeClosed⟩

theoremₛ extendAll_models (h : M.Models ZFC) : M.SatisfiesSentence extendAll := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoExtendAllLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  exact fun _ _ _ _ _ _ _ _ P hw wk reg t => t.extend_all ⟨h,hw,wk,reg⟩ P

theoremₛ extendAll_derives : Derives ZFC extendAll :=
  of_models (.zf .extensionality) fun _ => extendAll_models

theoremₛ extendAll_in_L_derives : Derives ZF (inL extendAll) :=
  in_L _ fun _ h => extendAll_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
