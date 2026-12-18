import RectangleAxis
import VerticalCohen

/-! The full product test at every outside coordinate of an executed powerset matrix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
variable (M : Structure.{u}) in
set_predicate Axes_d / axes_m (b W L) in M :=
  ⟪∀ S F G H K γ B R D V i P Q A T t,
    Cell_d(L,S,F,G) → Cell_d(L,W,H,K) → entry_sat_l(γ,B,F) → entry_sat_l(γ,R,G) →
    entry_sat_l(γ,D,H) → entry_sat_l(γ,V,K) → i ∈ γ → Pick_d(W,i,A,T,t) →
    ¬ Pick_d(S,i,A,T,t) → check_sat_l(b,P,A) → check_sat_l(b,Q,T) →
    Axis_d(b,i,t,B,R,P,Q,D,V)⟫

theoremₛ axes (hw : M.IsOmega w) (pow : M.IsPowerSetOf X W) (mat : Grid_d pairs w b δ X L)
    (exec : Executed_d pairs w b δ L) : Axes_d M b W L := by
  intro S F G H K γ B R D V i P Q A T t lo top hb hr hd hv ig sel miss ca ct
  obtain_dep ⟨U,uw,dis,pick⟩ := single_plan Z sel miss
  obtain_dep ⟨H',K',mid⟩ := (mat.2.1 U ((pow U).mpr uw)).2
  have sw := (pow S).mp (((mat.2.2.1 _ _ _).mp lo).1)
  exact slot_projection Z hw mat lo top sw hb hr hd hv mid (exec _ _ _ mid).1 uw dis ig pick ca ct

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate AxesLaw_d / axesLaw_m () in M using I, hE :=
  ⟪∀ w b δ W X L, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(X,W) →
    Grid_d(w,b,δ,X,L) → Executed_d(w,b,δ,L) → SupportsMaps_d(w,b,W,L) ∧ Axes_d(b,W,L)⟫

noncomputable def axesLaw : Sentence := ⟨axesLaw_m,axesLaw_m_freeClosed⟩

/-- Small name supports and the full product test at every
unused checked coordinate, on the very same matrix. -/
theoremₛ derives_axes : Derives ZFC axesLaw := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (axesLaw_sat_l I C.1 η).mpr
  intro _ _ _ _ _ _ hw pow mat exec
  exact ⟨bound_maps C enum onto hw pow mat exec,axes C hw pow mat exec⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate IndependentProducts_d / independentProducts_m (w γ P Q r) in M using I, hE :=
  ⟪∃ b δ A T t S X L, (∀ x, ¬ x ∈ b) ∧ Formula.satisfies_isSuccessor_iff(δ,γ) ∧
    check_sat_l(b,P,A) ∧ check_sat_l(b,Q,T) ∧ check_sat_l(b,r,t) ∧ Constant_d(S,γ,A,T,t) ∧
    Formula.satisfies_isPowerSet_iff(X,S) ∧ Grid_d(w,b,δ,X,L) ∧ Executed_d(w,b,δ,L) ∧
    SupportsMaps_d(w,b,S,L) ∧ Axes_d(b,S,L)⟫

theoremₛ independent_products (hw : M.IsOmega w) (pr : SupportedProducts_d pairs w γ P Q r) :
    IndependentProducts_d pairs w γ P Q r := by
  rcases pr with ⟨b,δ,A,T,t,S,X,L,hb,hd,ca,ct,cy,c,power,mat,exec,supp⟩
  exact ⟨b,δ,A,T,t,S,X,L,hb,hd,ca,ct,cy,c,power,mat,exec,supp,axes Z hw power mat exec⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CohenMatrix_d / cohenMatrix_m () in M using I, hE :=
  ⟪∀ γ, Formula.satisfies_isOrdinal_iff(γ) → ∃ w P Q r, Formula.satisfies_isOmega_iff(w) ∧
    cohen_sat_l(w,P,Q) ∧ top_sat_l(P,Q,r) ∧ IndependentProducts_d(w,γ,P,Q,r)⟫

noncomputable def cohenMatrix : Sentence := ⟨cohenMatrix_m,cohenMatrix_m_freeClosed⟩

theoremₛ derives_cohen_matrix : Derives ZFC cohenMatrix := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  have sat := FirstOrderSemantics.sound_l C derives_cohen_support
  rw [Structure.satisfiesSentence_iff] at sat
  apply (cohenMatrix_sat_l I C.1 η).mpr
  intro γ og
  rcases (cohenSupport_sat_l I C.1 (Definable.nilEnv γ)).mp (sat (fun _ => γ)) γ og with
    ⟨w,P,Q,r,hw,spec,top,pr⟩
  exact ⟨w,P,Q,r,hw,spec,top,independent_products C hw pr⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
