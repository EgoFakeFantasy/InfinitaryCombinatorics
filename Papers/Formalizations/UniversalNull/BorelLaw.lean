import Formalizations.UniversalNull.CutsGenerate
import Formalizations.UniversalNull.ChargeInjection

/-! Atomless Borel probability in the object model. Countable additivity is given by finite additivity and continuity from below. Normalization is up to equality of reals, not a distinguished representation of one. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Law_d / law_m (w P μ) in M using I₀ :=
  ⟪(∀ X, borel_sat_l(w,P,X) → ∃ r, entry_sat_l(X,r,μ)) ∧
    (∀ X r s, entry_sat_l(X,r,μ) → entry_sat_l(X,s,μ) → Formula.satisfies_extensionalEq_iff_eq(r,s)) ∧
    (∀ X r, entry_sat_l(X,r,μ) → borel_sat_l(w,P,X) ∧ unitReal_sat_l(w,r) ∧
      ((∀ x ∈ X, ∀ y ∈ X, Formula.satisfies_extensionalEq_iff_eq(x,y)) → ¬ nonzeroValue_sat_l(r)) ∧
      (Formula.satisfies_extensionalEq_iff_eq(X,P) → ∀ t, unitReal_sat_l(w,t) → valueLE_sat_l(t,r))) ∧
    (∀ X Y U r s t, entry_sat_l(X,r,μ) → entry_sat_l(Y,s,μ) → entry_sat_l(U,t,μ) →
      Y ⊆ X → Laws.minus_sat_l(X,Y,U) → realSum_sat_l(w,s,t,r)) ∧
    ∀ F U r t, Formula.satisfies_cardinalLessOrEqual_iff(F,w) → rising_sat_l(F) →
      Formula.satisfies_isUnion_iff(U,F) → entry_sat_l(U,r,μ) → unitReal_sat_l(w,t) →
      (∀ X ∈ F, ∃ s, entry_sat_l(X,s,μ) ∧ valueLE_sat_l(s,t)) → valueLE_sat_l(r,t)⟫

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)

include ma
theoremₛ borel (xr : ent X r μ) : bor X := (ma.2.2.1 _ _ xr).1
theoremₛ price (xr : ent X r μ) : val r := (ma.2.2.1 _ _ xr).2.1
theoremₛ unique (xr : ent X r μ) (xs : ent X s μ) : r = s := ma.2.1 _ _ _ xr xs
theoremₛ diffuse (xr : ent X r μ) (atMost : ∀ x, M.mem x X → ∀ y, M.mem y X → x = y) :
    ¬ NonzeroValue_d M r := (ma.2.2.1 _ _ xr).2.2.1 atMost
theoremₛ normalized (pr : ent P r μ) (hs : val s) : ValueLE_d M s r :=
  (ma.2.2.1 _ _ pr).2.2.2 rfl _ hs
theoremₛ subtract (xr : ent X r μ) (ys : ent Y s μ) (ut : ent U t μ)
    (sub : M.MemberSubset Y X) (diff : Minus_d M X Y U) : RealSum_d pairs w s t r :=
  ma.2.2.2.1 _ _ _ _ _ _ xr ys ut sub diff
theoremₛ continuous (cnt : card F w) (rise : Rising_d M F) (un : M.IsUnionOf U F)
    (ur : ent U r μ) (ht : val t)
    (upper : ∀ X, M.mem X F → ∃ s, ent X s μ ∧ ValueLE_d M s t) : ValueLE_d M r t :=
  ma.2.2.2.2 _ _ _ _ cnt rise un ur ht upper

include hw in
theoremₛ mono (xr : ent X r μ) (ys : ent Y s μ) (sub : M.MemberSubset X Y) : ValueLE_d M r s := by
  obtainₛ U,cut := ⟪x ∈ Y | x ∉ X⟫
  obtain ⟨t,ut⟩ := ma.1 U (borel_minus Z hw (borel Z ma ys) (borel Z ma xr) cut)
  have add := subtract Z ma ys xr ut sub cut
  have hr := price Z ma xr
  have hs := price Z ma ys
  apply from_error hr hs (1+1 : Mesh Z hw)
  intro n
  exact le_trans (le_add_of_nonneg_right (Mesh.nonneg _)) (sum_error hr (price Z ma ut) hs add n).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
