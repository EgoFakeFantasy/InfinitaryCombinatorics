import Formalizations.UniversalNull.LowerReadings
import Formalizations.UniversalNull.PreparationSubset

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
variable {Ω : M.Domain → Prop}

namespace Fibres
variable (sys : Fibres M B R B D S) (gen : Generic_d M B R B Ω)
variable (he : M.mem e D) (hit : ∃ p, M.mem p e ∧ Ω p)
variable (hd : M.mem d D) (ed : ent e d S)
include Z sys gen he hit hd ed

theoremₛ earlier_hit : ∃ p, M.mem p d ∧ Ω p := by
  have g := sys.local_generic Z he gen hit
  obtain_dep ⟨b,gb⟩ := g.inhabited
  obtainₛ E,cut := ⟪p ∈ e | ∃ q ∈ d, entry_sat_l(p,q,R)⟫
  obtain_dep ⟨p,gp,hp⟩ := g.meets b gb E (by
    intro r hr
    obtain_dep ⟨q,hq,reduces⟩ := sys.project e d he hd ed r hr.1
    have cmp := reduces q hq ((sys.localOrder hd).refl q hq)
    obtain_dep ⟨u,hu,ur,uq⟩ := sys.reflect e d he hd ed r q hr.1 hq cmp
    exact ⟨u,⟨hu,(sys.inside e he u hu).2,ur⟩,(cut u).mpr ⟨hu,q,hq,uq⟩⟩)
  obtain_dep ⟨_,q,hq,pq⟩ := (cut p).mp hp
  exact ⟨q,hq,gen.upward p q gp.2 (sys.inside d hd q hq).1 pq⟩

/-- An earlier positive decision already belonging to the generic can be
refined inside any later stage hit by the same generic. -/
theoremₛ refine_hit (hq : M.mem q d) (gq : Ω q) :
    ∃ p, (M.mem p e ∧ Ω p) ∧ ent p q R := by
  have g := sys.local_generic Z he gen hit
  obtain_dep ⟨b,gb⟩ := g.inhabited
  obtainₛ E,cut := ⟪p ∈ e | entry_sat_l(p,q,R) ∨
    ∀ u ∈ e, entry_sat_l(u,p,R) → ¬ entry_sat_l(u,q,R)⟫
  obtain_dep ⟨p,gp,hp⟩ := g.meets b gb E (by
    intro r hr
    by_cases yes : ∃ u, M.mem u e ∧ ent u r R ∧ ent u q R
    · obtain_dep ⟨u,hu,ur,uq⟩ := yes
      exact ⟨u,⟨hu,(sys.inside e he u hu).2,ur⟩,(cut u).mpr ⟨hu,.inl uq⟩⟩
    exact ⟨r,below_refl_l (sys.localOrder he) hr.1 hr.2.1,
      (cut r).mpr ⟨hr.1,.inr fun u hu ur uq => yes ⟨u,hu,ur,uq⟩⟩⟩)
  rcases ((cut p).mp hp).2 with pq | no
  · exact ⟨p,gp,pq⟩
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp.2 gq
  have hr := gen.proper r gr
  obtain_dep ⟨u,hu,up,uq⟩ := sys.reflect e d he hd ed p q gp.1 hq ⟨r,⟨hr.1,hr.2,rp⟩,rq⟩
  exact (no u hu up uq).elim

theoremₛ refine_rows (I H : M.Domain) :
    ∃ J, ∀ i, M.mem i I → ((∃ p, (M.mem p d ∧ Ω p) ∧ ent i p H) ↔
      ∃ q, (M.mem q e ∧ Ω q) ∧ ent i q J) := by
  obtainₛ E,join := ⟪I ∪ e⟫
  obtainₛ J,gr,read := ⟪i,q ∈ E | present_sat_l(d,R,H,i,q)⟫ using pairs
  refine ⟨J,?_⟩
  intro i hi
  constructor
  · rintro ⟨p,⟨hp,gp⟩,ip⟩
    obtain_dep ⟨q,gq,qp⟩ := sys.refine_hit Z gen he hit hd ed hp gp
    exact ⟨q,gq,(read i q).mpr ⟨(join i).mpr (.inl hi),(join q).mpr (.inr gq.1),p,hp,qp,ip⟩⟩
  rintro ⟨q,gq,iq⟩
  obtain_dep ⟨_,_,p,hp,qp,ip⟩ := (read i q).mp iq
  exact ⟨p,⟨hp,gen.upward q p gq.2 (sys.inside d hd p hp).1 qp⟩,ip⟩
end Fibres

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
