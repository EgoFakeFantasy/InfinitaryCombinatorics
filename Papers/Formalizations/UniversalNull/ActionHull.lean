import YesMetaZFC.SetTheory.CountableHull
import GuardrailPacking
import Formalizations.UniversalNull.Coordinates

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
open Support
local_alias "autoD" => Aut_d M A R A

section
variable (M : Structure.{u})
set_predicate Adjacent_d / adjacent_m (k s h) bound in M :=
  ⟪composite_sat_l(h,s,k) ∨ composite_sat_l(k,s,h)⟫
set_predicate AdjacentTo_d / adjacentTo_m (S h k) in M :=
  ⟪∃ s ∈ S, composite_sat_l(h,s,k) ∨ composite_sat_l(k,s,h)⟫
end

include Z in
theoremₛ all_actions (A R : M.Domain) : ∃ X, ∀ h, M.mem h X ↔ autoD h := by
  obtainₛ Q,space := ⟪A ⟶ A⟫ using pairs
  obtainₛ X,cut := ⟪h ∈ Q | aut_sat_l(A,R,A,h)⟫
  refine ⟨X,fun h => (cut h).trans ⟨And.right,?_⟩⟩
  exact fun aut => ⟨(space h).mpr (aut_bij_l Z.1 (KP.exists_pair kp) aut).1.1,aut⟩

include Z in
theoremₛ aut_same (a : autoD f) (b : autoD g)
    (agree : ∀ x y, ent x y f ↔ ent x y g) : f = g :=
  (show M.IsSetRelation pairs f from a.graph).eq_of_pairMember_iff Z.1 b.graph agree

theorem reverse_action (ak : autoD k) (s : autoD g) (inv : ∀ x y, ent x y f ↔ ent y x g)
    (c : Composite_d M k g h) : Composite_d M h f k := by
  intro x y
  constructor
  · intro ky
    obtain ⟨z,yz⟩ := s.total y (ak.domain x y ky).2
    exact ⟨z,(c x z).mpr ⟨y,ky,yz⟩,(inv z y).mpr yz⟩
  rintro ⟨z,xz,zy⟩
  obtain ⟨u,xu,uz⟩ := (c x z).mp xz
  exact (s.injective u y z uz ((inv z y).mp zy)) ▸ xu

include hw in
theoremₛ count_neighbors (small : card S w) (gens : ∀ s, M.mem s S → autoD s) (ah : autoD h)
    (sub : ∀ k, M.mem k K → autoD k ∧ AdjacentTo_d M S h k) : card K w := by
  let ρ := (Definable.nilEnv h).push h
  let φ : BinarySchema 1 := {code := closedₛ[adjacent_m_freeClosed] adjacent_m}
  have read s k : φ.denote ρ s k ↔ Adjacent_d M k s h :=
    readₛ adjacent_sat_l M Z.1 ((ρ.push s).push k)
  refine ZFC.countable_cover_l pairs Z hw φ ρ small ?_ ?_
  · intro s hs D cut
    obtain_dep ⟨g,ag,inv⟩ := aut_inverse_l zf (gens s hs)
    obtain_dep ⟨p,ap,cp⟩ := aut_comp_l zf ah (gens s hs)
    obtain_dep ⟨q,aq,cq⟩ := aut_comp_l zf ah ag
    obtainₛ I,one := ⟪{p,q}⟫
    refine CantorMass.trans Z (CantorMass.inc Z ?_)
      (ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw one))
    intro k hk
    obtain_dep ⟨kK,close⟩ := (cut k).mp hk
    have ak := (sub k kK).1
    apply (one k).mpr
    rcases (read s k).mp close with c | c
    · exact .inl (aut_same Z ak ap (fun x y => (c x y).trans (cp x y).symm))
    have back := reverse_action ak (gens s hs) inv c
    exact .inr (aut_same Z ak aq (fun x y => (back x y).trans (cq x y).symm))
  intro k hk
  obtain_dep ⟨_,s,hs,hk'⟩ := sub k hk
  exact ⟨s,hs,(read s k).mpr hk'⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
