import Formalizations.UniversalNull.PreparationFibres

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

theoremₛ many_turns (px : prod X a I) (hj : M.IsSetInjectionFromTo pairs J X a)
    (hx : M.mem x I) (hK : ∀ i, M.mem i K ↔ M.mem i a ∧ Turn_d M a I J i x) :
    card a K := by
  obtainₛ f,ff,read := ⟪n ∈ a ↦ i ∈ K | ∃ b, kpair_sat_l(b,n,x) ∧ entry_sat_l(b,i,J)⟫ using pairs
  case total =>
    intro n hn
    obtain_dep ⟨b,hb⟩ := (pairs).total n x
    obtain_dep ⟨i,_,bi⟩ := hj.1.2.2 b ((px b).mpr ⟨n,hn,x,hx,hb⟩)
    exact ⟨i,b,hb,bi⟩
  case unique =>
    rintro n _ i j ⟨b,hb,bi⟩ ⟨c,hc,cj⟩
    exact hj.1.1.2 b i j bi ((pairs).unique hc hb ▸ cj)
  case bound =>
    rintro n i hn ⟨b,hb,bi⟩
    exact (hK i).mpr ⟨hj.1.output_mem_of_pairMember bi,hx,n,hn,b,hb,bi⟩
  refine ⟨f,ff,?_⟩
  intro n m i ni mi
  obtain_dep ⟨_,b,hb,bi⟩ := (read n i).mp ni
  obtain_dep ⟨_,c,hc,ci⟩ := (read m i).mp mi
  exact (kpair_injective_l M (hj.2 b c i bi ci ▸ hb) hc).1

variable (M : Structure.{u}) in
set_predicate Refinement_d / refinement_m (q i s R) bound in M :=
  ⟪∃ t p, entry_sat_l(i,t,s) ∧ point_sat_l(t,p) ∧ entry_sat_l(q,p,R)⟫

theoremₛ count_refinements (ord : Cond_order_d M e R z) (nz : ∀ q, M.mem q e → q ≠ z)
    (ccc : Ccc_d M pairs w e R z)
    (has : ∀ i, M.mem i K → ∃ q, M.mem q e ∧ Refinement_d M q i s R)
    (sep : ∀ i j q r, M.mem i K → M.mem j K → M.mem q e → M.mem r e →
      Refinement_d M q i s R → Refinement_d M r j s R → Cmp_d M e R z q r → i = j) :
    card K w := by
  let ρ := ((Definable.nilEnv R).push R).push s
  let φ : BinarySchema 2 := {code := closedₛ[refinement_m_freeClosed] refinement_m}
  have read i q : φ.denote ρ i q ↔ Refinement_d M q i s R :=
    readₛ refinement_sat_l M Z.1 ((ρ.push i).push q)
  obtain_dep ⟨f,ff,ok⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := K) (Y := e) (by
    intro i hi
    obtain_dep ⟨q,hq,h⟩ := has i hi
    exact ⟨q,hq,(read i q).mpr h⟩)
  have eq i j q r (iq : ent i q f) (jr : ent j r f) (c : Cmp_d M e R z q r) : i = j :=
    sep i j q r (ff.input_mem_of_pairMember iq) (ff.input_mem_of_pairMember jr)
      (ff.output_mem_of_pairMember iq) (ff.output_mem_of_pairMember jr)
      ((read i q).mp (ok i q iq)) ((read j r).mp (ok j r jr)) c
  obtainₛ Y,ran := ⟪ranₛ(f)⟫
  have bound : card Y w := by
    apply ccc
    constructor
    · intro p hp
      obtain_dep ⟨i,ip⟩ := (ran p).mp hp
      exact ⟨ff.output_mem_of_pairMember ip,nz p (ff.output_mem_of_pairMember ip)⟩
    intro q r hq hr cmp
    obtain_dep ⟨i,iq⟩ := (ran q).mp hq
    obtain_dep ⟨j,jr⟩ := (ran r).mp hr
    exact ff.1.2 j q r (eq i j q r iq jr cmp ▸ iq) jr
  refine CantorMass.trans Z ⟨f,⟨ff.1,ff.2.1,?_⟩,?_⟩ bound
  · intro i hi
    obtain_dep ⟨q,_,iq⟩ := ff.2.2 i hi
    exact ⟨q,(ran q).mpr ⟨i,iq⟩,iq⟩
  intro i j q iq jq
  have hq := ff.output_mem_of_pairMember iq
  exact eq i j q q iq jq ⟨q,⟨hq,nz q hq,ord.refl q hq⟩,ord.refl q hq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
