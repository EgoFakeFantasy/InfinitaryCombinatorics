import Formalizations.UniversalNull.CoinLaw
import Formalizations.UniversalNull.FixedQuantiles

/-! Conversely, any chart pushes an atomless law with conull domain to a genuine atomless Borel probability. -/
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

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)
variable (ch : Chart_d pairs w P D f)

include ma in
theoremₛ image_table (D f : M.Domain) : ∃ ν, ∀ X r, ent X r ν ↔ bor X ∧ ∃ Y, Pre_d M D f X Y ∧ ent Y r μ := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ T,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ W,un := ⟪Q ∪ T⟫
  obtainₛ ν,graph,read := ⟪X,r ∈ W | borel_sat_l(w,P,X) ∧
    ∃ Y, pre_sat_l(D,f,X,Y) ∧ entry_sat_l(Y,r,μ)⟫ using pairs
  refine ⟨ν,fun X r => (read _ _).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨b,Y,pre,yr⟩
  exact ⟨(un _).mpr (.inl ((pq _).mpr b.1)),(un _).mpr (.inr ((space _).mpr
    (price Z ma yr).1)),b,Y,pre,yr⟩

variable (tab : ∀ X r, ent X r ν ↔ bor X ∧ ∃ Y, Pre_d M D f X Y ∧ ent Y r μ)

include hw ma ch tab in
theoremₛ chart_law (d : Conull_d M P μ D) : Law_d pairs w P ν := by
  have ff := ch.2.2.1.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro X bx
    obtain ⟨Y,pre⟩ := pre_exists Z D f X
    obtain ⟨r,yr⟩ := ma.1 _ (ch.2.2.2.1 _ _ bx pre)
    exact ⟨r,(tab _ _).mpr ⟨bx,Y,pre,yr⟩⟩
  · intro X r s xr xs
    obtain ⟨_,Y,a,yr⟩ := (tab _ _).mp xr
    obtain ⟨_,U,b,us⟩ := (tab _ _).mp xs
    exact unique Z ma yr (pre_unique Z b a ▸ us)
  · intro X r xr
    obtain ⟨bx,Y,pre,yr⟩ := (tab _ _).mp xr
    refine ⟨bx,price Z ma yr,?_,?_⟩
    · intro sing
      apply diffuse Z ma yr
      intro x xx y yy
      obtain ⟨_,u,ux,xu⟩ := (pre _).mp xx
      obtain ⟨_,v,vx,yv⟩ := (pre _).mp yy
      exact ch.2.2.1.2 x y u xu (sing v vx u ux ▸ yv)
    intro eq t ht
    subst X
    obtain ⟨s,ps⟩ := ma.1 _ bx
    have cap : Cap_d M D P Y := by
      intro x
      rw [pre x]
      exact ⟨fun h => ⟨h.1,ch.1.1 _ h.1⟩,fun h => ⟨h.1,ff.2.2 _ h.1⟩⟩
    obtain ⟨u,yu,us⟩ := restrict_conull Z hw ma d ps cap
    have e := unique Z ma yu yr
    subst u
    exact transitive Z hw ht (price Z ma ps) (price Z ma yr) (normalized Z ma ps ht) us.2
  · intro X Y U r s t xr ys ut sub diff
    obtain ⟨_,A,a,ar⟩ := (tab _ _).mp xr
    obtain ⟨_,B,b,bs⟩ := (tab _ _).mp ys
    obtain ⟨_,V,v,vt⟩ := (tab _ _).mp ut
    exact subtract Z ma ar bs vt (pre_mono b a sub) (pre_diff Z ff a b v diff)
  intro F U r t cnt rise un ur ht lim
  obtain ⟨_,V,pre,vr⟩ := (tab _ _).mp ur
  obtain ⟨R,sz,fam⟩ := pre_family Z D f cnt
  have pf : PreFamily_d M D f F R := fam
  refine continuous Z ma sz (pre_rising rise pf) (union_pre pf un pre) vr ht ?_
  intro Y yr
  obtain ⟨X,xf,a⟩ := pf.1 _ yr
  obtain ⟨s,xs,le⟩ := lim _ xf
  obtain ⟨_,B,b,bs⟩ := (tab _ _).mp xs
  exact ⟨s,pre_unique Z b a ▸ bs,le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
