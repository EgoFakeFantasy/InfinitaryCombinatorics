import Formalizations.UniversalNull.NameChoice

/-! The parameterised form of the three successive choices in CountableSupport.CanonicalNames. Parameters may include the generic filter. -/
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
open Forest RandomInput
variable (ord : Cond_order_d M e J e) (hb : M.mem b e)
local_alias "At" => extension_l M zf e J e
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

include ord in
theoremₛ choose_step {n : Nat} (φ : UnarySchema (n+2)) (ρ : Env M n)
    (names : ∀ i, Name_d M e (ρ.bound i)) :
    ∃ A T t, Name_d M e A ∧ Name_d M e T ∧ Name_d M e t ∧
      ∀ Γ, Generic_d M e J e Γ → ∀ η : Env (At Γ) n,
        (∀ i, Qval_d M e J e Γ (ρ.bound i) (η.bound i)) →
        ∀ X Y Z', Qval_d M e J e Γ A X → Qval_d M e J e Γ T Y → Qval_d M e J e Γ t Z' →
          (∃ Q V p, Formula.satisfies (((η.push V).push Q).push p) φ.code.erase) →
          Formula.satisfies (((η.push Y).push X).push Z') φ.code.erase := by
  let carrier : UnarySchema (n+1) := ⟨.existsE φ.code⟩
  let relation : UnarySchema n := ⟨.existsE carrier.code⟩
  obtain_dep ⟨T,nt,pt⟩ := choose_value Z ord relation ρ names
  obtain_dep ⟨A,na,pa⟩ := choose_value Z ord carrier (ρ.push T) (Fin.cases nt names)
  obtain_dep ⟨t,nh,ph⟩ := choose_value Z ord φ ((ρ.push T).push A) (Fin.cases na (Fin.cases nt names))
  refine ⟨A,T,t,na,nt,nh,?_⟩
  rintro Γ γ η vals X Y Z' ax ty tz ⟨Q,V,p,real⟩
  have et : Formula.satisfies (η.push Y) (.existsE carrier.code.erase) := by
    apply pt Γ γ η vals Y ty
    exact ⟨V,(Formula.satisfies_exists_iff _ _).mpr
      ⟨Q,(Formula.satisfies_exists_iff _ _).mpr ⟨p,real⟩⟩⟩
  have ea : Formula.satisfies ((η.push Y).push X) (.existsE φ.code.erase) :=
    pa Γ γ (η.push Y) (Fin.cases ty vals) X ax ((Formula.satisfies_exists_iff _ _).mp et)
  exact ph Γ γ ((η.push Y).push X) (Fin.cases ax (Fin.cases ty vals)) Z' tz
    ((Formula.satisfies_exists_iff _ _).mp ea)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
