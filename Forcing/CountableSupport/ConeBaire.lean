import ConeLaws
import MatrixLCU

/-! Two simultaneous LCU witnesses at every eligible cofinality of the Cohen matrix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal InternalRelation
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ξ₀ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Baire_d / baire_m (w X R T) in M using I :=
  ⟪Formula.satisfies_isFunctionSpace_iff(X,w,w) ∧
    ∀ x ∈ X, ∀ y ∈ X, (entry_sat_l(x,y,R) ↔ Values.eventually_sat_l(w,x,y)) ∧
      (entry_sat_l(x,y,T) ↔ ¬ Stem.matches_sat_l(w,x,y))⟫

/-- Use the same copy of Baire space for both relations. -/
theoremₛ baire (w : M.Domain) : ∃ X R T, Baire_d pairs w X R T := by
  obtainₛ X,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ R,_rel,r := ⟪x, y ∈ X | Values.eventually_sat_l(w,x,y)⟫ using pairs
  obtainₛ T,_rel',t := ⟪x, y ∈ X | ¬ Stem.matches_sat_l(w,x,y)⟫ using pairs
  exact ⟨X,R,T,space,fun x hx y hy =>
    ⟨(r x y).trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩,
     (t x y).trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩⟩⟩

/-- Restrict the single function in the terminal extension.
The graph of the restriction works for both LCU assertions. -/
theoremₛ matrix (codes : Baire_d pairs w X R T) (fam : Matrix.Witness_d pairs w γ)
    (sub : M.MemberSubset α γ) (cf : M.IsCofinality pairs κ α) (large : M.mem w κ) :
    LCU_d pairs X X R κ ∧ LCU_d pairs X X T κ := by
  obtain_dep ⟨f,⟨⟨W,ff⟩,good⟩,tail,_⟩ := fam
  obtain_dep ⟨g,rest⟩ := ZF.exists_restriction zf pairs f α
  have fg := rest.isSetFunctionFromTo ff sub
  have fn : func g α X := by
    refine ⟨fg.1,fg.2.1,fun i hi => ?_⟩
    obtain_dep ⟨x,_,ix⟩ := fg.2.2 i hi
    exact ⟨x,(codes.1 x).mpr (good i x ((rest.2 i x).mp ix).2),ix⟩
  rw [← lcu_cf Z cf,← lcu_cf Z cf]
  refine ⟨⟨g,fn,fun y hy => ?_⟩,g,fn,fun y hy => ?_⟩
  · obtain_dep ⟨a,ha,law⟩ := tail α κ sub cf large y ((codes.1 y).mp hy)
    exact ⟨a,ha,fun i hi ai x hx ix le =>
      (law i hi ai x ((rest.2 i x).mp ix).2).2 ((codes.2 x hx y hy).1.mp le)⟩
  obtain_dep ⟨a,ha,law⟩ := tail α κ sub cf large y ((codes.1 y).mp hy)
  exact ⟨a,ha,fun i hi ai x hx ix ed =>
    (codes.2 x hx y hy).2.mp ed (law i hi ai x ((rest.2 i x).mp ix).2).1⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MatrixLaw_d / matrixLaw_m () in M using I :=
  ⟪∀ w γ, Matrix.witness_sat_l(w,γ) →
    (∃ X R T, Baire_d(w,X,R,T)) ∧
    ∀ X R T, Baire_d(w,X,R,T) → ∀ α κ, α ⊆ γ →
      Formula.satisfies_isCofinality_iff(κ,α) → w ∈ κ → LCU_d(X,X,R,κ) ∧ LCU_d(X,X,T,κ)⟫

noncomputable def matrixLaw : Sentence := ⟨matrixLaw_m,matrixLaw_m_freeClosed⟩

theoremₛ derives_matrix : Derives ZFC matrixLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (matrixLaw_sat_l I C.1 η).mpr fun w _ fam =>
    ⟨baire C w,fun _ _ _ codes _ _ => matrix C codes fam⟩

end Cones
end InfinitaryCombinatorics.CountableSupport
