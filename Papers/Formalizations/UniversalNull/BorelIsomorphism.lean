import Formalizations.UniversalNull.InverseQuantile

/-! Object ZFC proves an isomorphism on conull Borel sets for any two atomless laws. The image clause of Chart follows from the measurable inverse. -/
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
set_predicate BorelIsomorphism_d / borelIsomorphism_m () bound in M using I₀ :=
  ⟪∀ w P μ ν, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Laws.law_sat_l(w,P,μ) → Laws.law_sat_l(w,P,ν) →
    ∃ D E f g, Laws.isomorphism_sat_l(w,P,μ,ν,D,E,f,g)⟫

def borelIsomorphism : Sentence := ⟨borelIsomorphism_m,borelIsomorphism_m_freeClosed⟩

theoremₛ derives_borelIsomorphism : Derives ZFC borelIsomorphism := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  apply (borelIsomorphism_sat_l I₀ z.1 η).mpr
  intro w P μ ν hw py ma mb
  exact isomorphic z hw py ma mb

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)

include ma mb in
theoremₛ chart (iso : Isomorphism_d pairs w P μ ν D E f g)
    (small : ∀ X, Negligible_d M μ X → CantorMass.Null_d pairs w P X) : Chart_d pairs w P D f := by
  obtain ⟨d,_,pf,pg,inv⟩ := iso
  have bd := conull_borel Z ma d
  obtain ⟨U,n,cut⟩ := d
  refine ⟨bd,⟨U,small _ n,fun x xp nx => Classical.byContradiction fun h =>
    nx ((cut x).mpr ⟨xp,h⟩)⟩,⟨pf.1,?_⟩,fun X Y bx pre => matched_pre Z ma (pf.2 X bx) pre,?_⟩
  · exact fun x y z xz yz => pg.1.1.2 z x y ((inv _ _).mp xz) ((inv _ _).mp yz)
  intro Y by' X image
  apply matched_pre Z mb (pg.2 _ by')
  intro x
  rw [image x]
  constructor
  · rintro ⟨y,yy,yx⟩
    have xy := (inv _ _).mp yx
    exact ⟨pg.1.input_mem_of_pairMember xy,y,yy,xy⟩
  rintro ⟨_,y,yy,xy⟩
  exact ⟨y,yy,(inv _ _).mpr xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
