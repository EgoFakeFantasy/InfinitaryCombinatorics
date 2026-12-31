import Formalizations.UniversalNull.VoterLaw
import Formalizations.UniversalNull.ProfileMean

/-! Internalize all of the readings at once. In particular, the choice of
column and its mean is made by Replacement and Choice inside the model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate AtColumn_d / atColumn_m (r j x T F w) bound in M using K₀ :=
  ⟪∃ U, entry_sat_l(j,U,F) ∧ reading_sat_l(w,T,U,x,r)⟫

set_predicate AtPrice_d / atPrice_m (r x T H F J w) bound in M using K₀ :=
  ⟪∃ g, column_sat_l(w,J,F,T,x,g) ∧ mean_sat_l(w,H,g,r)⟫
end

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M D V D)
variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U) (hx : M.mem x A)
variable (real : Realizations Z D V w A R o L T)
variable (panel : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : Positive_d pairs w B z H F)

include onto ord hw reg alg tab hx real panel in
theoremₛ column_exists : ∃ f, Column_d pairs w J F T x f := by
  obtain ⟨Q,_,ff,states⟩ := panel
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push F).push T).push x
  let φ : BinarySchema 4 := {code := closedₛ[atColumn_m_freeClosed] atColumn_m}
  have read j r : φ.denote ρ j r ↔ AtColumn_d pairs r j x T F w :=
    readₛ atColumn_sat_l pairs Z.1 ((ρ.push j).push r)
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := J) (Y := P) (by
    intro j hj
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
    obtain_dep ⟨r,hr⟩ := voter_digits Z enum onto ord hw reg alg tab (states _ _ ju) hx real
    exact ⟨r,(space r).mpr hr.1.1,(read j r).mpr ⟨U,ju,hr⟩⟩)
  refine ⟨f,?_,?_⟩
  · intro j hj
    obtain ⟨r,_,jr⟩ := fn.2.2 j hj
    obtain ⟨U,_,hr⟩ := (read _ _).mp (law _ _ jr)
    exact ⟨r,jr,hr.1,fun s js => fn.1.2 _ _ _ js jr⟩
  intro j hj U r ju jr
  obtain ⟨W,jw,hr⟩ := (read _ _).mp (law _ _ jr)
  exact ff.1.2 _ _ _ jw ju ▸ hr

theoremₛ reading_at (col : Column_d pairs w J F T x f)
    (hj : M.mem j J) (ju : ent j U F) :
    Reading_d pairs w T U x (atVoter Z col.1 hj) :=
  col.2 _ hj _ _ ju (voter_entry Z col.1 hj)

include onto ord hw reg alg tab real panel tr in
theoremₛ prices_exist :
    ∃ P f, M.IsFunctionSpace pairs P w w ∧ fn f A P ∧
      ∀ x r, ent x r f → ∃ g, Column_d pairs w J F T x g ∧ Mean_d pairs w H g r := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((((Definable.nilEnv w).push w).push J).push F).push H).push T
  let φ : BinarySchema 5 := {code := closedₛ[atPrice_m_freeClosed] atPrice_m}
  have read x r : φ.denote ρ x r ↔ AtPrice_d pairs r x T H F J w :=
    readₛ atPrice_sat_l pairs Z.1 ((ρ.push x).push r)
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := P) (by
    intro x hx
    obtain_dep ⟨g,col⟩ := column_exists Z enum onto ord hw reg alg tab hx real panel
    obtain_dep ⟨r,mr⟩ := mean_exists Z hw tr col.1
    exact ⟨r,(space _).mpr mr.1,(read x r).mpr ⟨g,col,mr⟩⟩)
  exact ⟨P,f,space,fn,fun x r xr => (read _ _).mp (law _ _ xr)⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
