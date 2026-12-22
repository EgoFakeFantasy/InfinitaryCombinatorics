import Formalizations.UniversalNull.FibreRows
import Formalizations.UniversalNull.RestrictionMap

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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
variable (oa : Cond_order_d M A R A) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs A R D V f) {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    (map : Dmap_d C S C A R A h)
local_alias "accept" => Accepted M f Ω

include oa oc pr gen map in
theoremₛ live_common_image (aok : accept a) (px : ent p x h) (qy : ent q y h)
    (ax : ent a x R) (ay : ent a y R) :
    ∃ r s, ent r p S ∧ ent r q S ∧ ent r s h ∧ accept s := by
  obtain_dep ⟨i,ai,gi⟩ := aok
  have ha := pr.1.input_mem_of_pairMember ai
  obtainₛ E,read := ⟪j ∈ D | ∃ r s, entry_sat_l(r,p,S) ∧ entry_sat_l(r,q,S) ∧
      entry_sat_l(r,s,h) ∧ entry_sat_l(s,j,f)⟫
  obtain_dep ⟨j,gj,je⟩ := gen.meets _ gi E (by
    intro k ki
    obtain_dep ⟨b,ba,bk⟩ := lift_below Z pr ai ki
    have bx := oa.trans _ _ _ ba.1 ha (map.domain _ _ px).2.1 ba.2.2 ax
    obtain_dep ⟨p₀,v,rp,pv,vb⟩ := map.lower_l oa px (q := b) ⟨ba.1,ba.2.1,bx⟩
    have by₀ := oa.trans _ _ _ ba.1 ha (map.domain _ _ qy).2.1 ba.2.2 ay
    have vy := oa.trans _ _ _ vb.1 ba.1 (map.domain _ _ qy).2.1 vb.2.2 by₀
    obtain_dep ⟨q₀,u,sq,qu,uv⟩ := map.lower_l oa qy (q := v) ⟨vb.1,vb.2.1,vy⟩
    obtain_dep ⟨r,ru,rv⟩ := map.compat _ _ _ _ qu pv ⟨u,below_refl_l oa uv.1 uv.2.1,uv.2.2⟩
    obtain_dep ⟨s,rs⟩ := map.total r ru.1 ru.2.1
    have hs := (map.domain _ _ rs).2
    have sb := oa.trans _ _ _ hs.1 vb.1 ba.1 (map.mono _ _ _ _ rs pv rv) vb.2.2
    obtain_dep ⟨j,jk,sj⟩ := lower_below Z pr bk (d := s) ⟨hs.1,hs.2,sb⟩
    exact ⟨j,jk,(read _).mpr ⟨jk.1,r,s,
      oc.trans _ _ _ ru.1 rp.1 (map.domain _ _ px).1.1 rv rp.2.2,
      oc.trans _ _ _ ru.1 sq.1 (map.domain _ _ qy).1.1 ru.2.2 sq.2.2,rs,sj⟩⟩)
  obtain_dep ⟨_,r,s,rp,rq,rs,sj⟩ := (read _).mp je
  exact ⟨r,s,rp,rq,rs,j,sj,gj⟩

include oa pr gen map in
theoremₛ live_dense_image (aok : accept a) :
    ∃ p x, ent p x h ∧ ent x a R ∧ accept x := by
  obtainₛ E,cut := ⟪x ∈ A | ∃ p, entry_sat_l(p,x,h)⟫
  have dense : DenseLabels_d M A R E := by
    intro x hx
    obtain_dep ⟨p,y,py,yx⟩ := map.dense x hx (proper Z hx)
    have hy := (map.domain _ _ py).2.1
    exact ⟨y,hy,(cut _).mpr ⟨hy,p,py⟩,yx⟩
  obtain_dep ⟨x,_,xe,xa,ax⟩ := live_dense Z oa pr gen E dense _ (live_mem Z pr aok) aok
  obtain_dep ⟨_,p,px⟩ := (cut _).mp xe
  exact ⟨p,x,px,xa,ax⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
