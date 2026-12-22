import Formalizations.UniversalNull.PrincipalLabelMap
import Formalizations.UniversalNull.TraceConditional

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (alg : BooleanZF.Cba_d pairs D V z) (big : BooleanZF.Boolean_d pairs A S o)
    (hom : BooleanZF.Cbh_d pairs D V z A S o F)
    (mono : ∀ x y t, ent x t F → ent y t F → x = y)
    (reg : Reg_map_d M C K C D V z H) (fh : fn H C D)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate TaggedTop_d / taggedTop_m (u R A S o Λ) in M using I₀ :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(Λ,u,A) ∧
    (∀ p X, entry_sat_l(p,X,Λ) → ¬ Formula.satisfies_extensionalEq_iff_eq(X,o)) ∧
    (∀ X ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(X,o) → ∃ p, entry_sat_l(p,X,Λ)) ∧
    ∀ p q X Y, entry_sat_l(p,X,Λ) → entry_sat_l(q,Y,Λ) →
      (entry_sat_l(p,q,R) ↔ entry_sat_l(X,Y,S))⟫

variable (tag : TaggedTop_d pairs u R A S o Λ)

include tag in
theoremₛ tag_map (nz : ∀ a, M.mem a u → a ≠ B) (px : ent p x Λ) (qy : ent q y Λ) :
    Cmp_d M u R B p q ↔ Cmp_d M A S o x y := by
  constructor
  · rintro ⟨r,⟨hr,_,rp⟩,rq⟩
    obtain_dep ⟨t,ht,rt⟩ := tag.1.1.2.2 _ hr
    exact ⟨t,⟨ht,tag.2.1 _ _ rt,(tag.2.2.2 _ _ _ _ rt px).mp rp⟩,
      (tag.2.2.2 _ _ _ _ rt qy).mp rq⟩
  rintro ⟨t,⟨ht,ne,tx⟩,ty⟩
  obtain_dep ⟨r,rt⟩ := tag.2.2.1 _ ht ne
  have hr := tag.1.1.input_mem_of_pairMember rt
  exact ⟨r,⟨hr,nz _ hr,(tag.2.2.2 _ _ _ _ rt px).mpr tx⟩,
    (tag.2.2.2 _ _ _ _ rt qy).mpr ty⟩

include tag mono reg hom fh in
theoremₛ labelled_image :
    ∃ W, fn W C u ∧ ∀ p l, ent p l W ↔ ∃ X Y, ent p X H ∧ ent X Y F ∧ ent l Y Λ := by
  obtainₛ W,fw,rule := ⟪p ∈ C ↦ l ∈ u | ∃ X Y, entry_sat_l(p,X,H) ∧
    entry_sat_l(X,Y,F) ∧ entry_sat_l(l,Y,Λ)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨X,hx,px⟩ := fh.2.2 p hp
    obtain_dep ⟨Y,hy,xy⟩ := hom.function.2.2 _ hx
    have ne : Y ≠ o := fun eq => (reg.domain _ _ px).2.2.2 (mono X z Y xy (eq.symm ▸ hom.zero))
    obtain_dep ⟨l,ly⟩ := tag.2.2.1 _ hy ne
    exact ⟨l,X,Y,px,xy,ly⟩
  case unique =>
    rintro p _ l r ⟨X,Y,px,xy,ly⟩ ⟨U,W,pu,uw,rw⟩
    obtain rfl := fh.1.2 _ _ _ px pu
    obtain rfl := hom.function.1.2 _ _ _ xy uw
    exact tag.1.2 _ _ _ ly rw
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,ly⟩
    exact tag.1.1.input_mem_of_pairMember ly
  refine ⟨W,fw,fun p l => (rule _ _).trans ⟨And.right,?_⟩⟩
  rintro ⟨X,Y,px,xy,ly⟩
  exact ⟨fh.input_mem_of_pairMember px,X,Y,px,xy,ly⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
