import Formalizations.UniversalNull.NullCuts
import Formalizations.UniversalNull.RowReservoir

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
variable {Φ : M.Domain}

variable (M : Structure.{u}) in
set_predicate StageBound_d / stageBound_m (r d U) bound in M :=
  ⟪∀ X, entry_sat_l(d,X,U) → X ⊆ r⟫

theoremₛ support_height (cat : Catalogue pairs a k c B D F L U)
    (reg : M.IsRegularCardinal pairs c) (ac : M.mem a c) :
    ∃ h, fn h D c ∧ ∀ d r, ent d r h → ∀ X, ent d X U → M.MemberSubset X r := by
  obtain_dep ⟨W,pw,fu⟩ := cat.supports
  let ρ := (Definable.nilEnv U).push U
  let φ : BinarySchema 1 := {code := closedₛ[stageBound_m_freeClosed] stageBound_m}
  have read d r : φ.denote ρ d r ↔ StageBound_d M r d U :=
    readₛ stageBound_sat_l M Z.1 ((ρ.push d).push r)
  obtain_dep ⟨h,fh,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := c) (by
    intro d hd
    obtain_dep ⟨X,hX,dx⟩ := fu.2.2 _ hd
    obtain_dep ⟨r,hr,xr⟩ := strict_bound Z reg ac ((pw _).mp hX) (cat.small _ _ dx)
    exact ⟨r,hr,(read _ _).mpr (fun Y dy => fu.1.2 _ _ _ dx dy ▸ xr)⟩)
  exact ⟨h,fh,fun d r dr => (read _ _).mp (law _ _ dr)⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SupportCuts_d / supportCuts_m (w T c D R S U) in M using I₀ :=
  ⟪∀ t ∈ D, ∀ α ∈ c, ∃ e ∈ D, entry_sat_l(e,t,S) ∧
    ∃ A J X Φ, birthCut_sat_l(w,T,t,e,R,A,J,X,Φ) ∧
      ∀ f ∈ D, entry_sat_l(f,e,S) →
        ∃ u ∈ D, entry_sat_l(f,u,S) ∧ entry_sat_l(u,t,S) ∧
          (∀ v ∈ D, entry_sat_l(f,v,S) → ∀ Y, entry_sat_l(v,Y,U) → Y ⊆ α → entry_sat_l(u,v,S)) ∧
          ∀ C K, pulled_sat_l(Φ,C,K) → fast_sat_l(w,A,A,X,J,K) → fast_sat_l(w,f,e,u,R,C)⟫

theoremₛ cuts_by_support (cat : Catalogue pairs a k c B D F L U)
    (reg : M.IsRegularCardinal pairs c) (ac : M.mem a c)
    (cuts : SupportCuts_d pairs w T c D R S U) :
    ∃ h, fn h D c ∧ NullCuts_d pairs w T c D R S h := by
  obtain_dep ⟨h,fh,above⟩ := support_height Z cat reg ac
  obtain_dep ⟨_,_,fu⟩ := cat.supports
  refine ⟨h,fh,?_⟩
  intro t ht α ha
  obtain_dep ⟨e,he,et,A,J,X,Φ,birth,later⟩ := cuts t ht α ha
  refine ⟨e,he,et,A,J,X,Φ,birth,?_⟩
  intro f hf fe
  obtain_dep ⟨u,hu,fu',ut,low,fast⟩ := later f hf fe
  refine ⟨u,hu,fu',ut,?_,fast⟩
  intro v hv fv r hr vr
  obtain_dep ⟨Y,_,vy⟩ := fu.2.2 v hv
  exact low _ hv fv _ vy (fun x hx =>
    (reg.1.1.mem ha).transitive r hr x (above _ _ vr _ vy _ hx))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
