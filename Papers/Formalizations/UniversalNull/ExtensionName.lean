import Formalizations.UniversalNull.PrescribedFibre
import Formalizations.UniversalNull.MatrixTarget
import YesMetaZFC.Model.Forcing.Maximum.Bounded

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
variable (ord : Cond_order_d M B R B) (hb : M.mem b B)
local_alias "Ext" => extension_l M zf B R B
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open RandomInput Forest

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate ExtendedGraph_d / extendedGraph_m (f L w) bound in M using J₀ :=
  ⟪(∃ P, Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isFunctionFromTo_iff(f,P,P)
      ∧ RandomInput.extends_sat_l(w,P,L,f)) ∧
    RandomInput.uniform_sat_l(w,f) ∧ RandomInput.separates_sat_l(w,f)⟫

def graphExtension : UnarySchema 2 := {
  code := closedₛ[extendedGraph_m_freeClosed] extendedGraph_m }

include ord hb in
theoremₛ extension_name (nt : Name_d M B t) (w : M.Domain) :
    ∃ f, Name_d M B f ∧ ∀ Ω, ∀ gen : Generic_d M B R B Ω,
      ∀ u : M.Domain → (Ext Ω).Domain, (∀ x r, Check_d M b x r → Qval_d M B R B Ω r (u x)) →
      ∀ L F, Qval_d M B R B Ω t L → Qval_d M B R B Ω f F →
      (∃ Y, ExtendedGraph_d (ip (preserves_zfc_l ord Z gen)) Y L (u w)) →
        ExtendedGraph_d (ip (preserves_zfc_l ord Z gen)) F L (u w) := by
  obtain_dep ⟨v,cv,nv,_⟩ := zf_check_l M zf hb w
  let ρ := ((Definable.nilEnv B).push v).push t
  have names : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nt (Fin.cases nv (fun i => i.elim0))
  obtain_dep ⟨f,nf,_,pick⟩ := maximum_l ord Z graphExtension ρ names
  refine ⟨f,nf,?_⟩
  rintro Ω gen u chk L F vl vf ⟨Y,good⟩
  have ez := preserves_zfc_l ord Z gen
  let η := ((Definable.nilEnv (u w)).push (u w)).push L
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vl (Fin.cases (chk _ _ cv) (fun i => i.elim0))
  have erase : graphExtension.code.erase = extendedGraph_m :=
    Definitional.ClosedFormula.erase_of_open extendedGraph_m extendedGraph_m_freeClosed
  have ex : Formula.satisfies η (.existsE graphExtension.code.erase) := by
    rw [erase]
    exact (Formula.satisfies_exists_iff _ _).mpr ⟨Y,(extendedGraph_sat_l (ip ez) ez.1 (η.push Y)).mpr good⟩
  obtain_dep ⟨p,gp,hp⟩ := (forcing_closed_truth_l zf ord gen (.existsE graphExtension.code.erase)
    graphExtension.code.closed ρ η vals).mpr ex
  have val : ∀ i, Qval_d M B R B Ω ((ρ.push f).bound i) ((η.push F).bound i) := Fin.cases vf vals
  have ok := (forcing_closed_truth_l zf ord gen graphExtension.code.erase graphExtension.code.closed
    (ρ.push f) (η.push F) val).mp ⟨p,gp,(pick p (gen.proper _ gp).1 (gen.proper _ gp).2).mp hp⟩
  rw [erase] at ok
  exact (extendedGraph_sat_l (ip ez) ez.1 (η.push F)).mp ok

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
