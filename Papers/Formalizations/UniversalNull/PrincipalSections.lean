import Formalizations.UniversalNull.SectionSup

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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)

include ord step big reg gen va vt gb oa in
theoremₛ hit_lower (hx : M.mem X D) (sx : hit X s') (ts : Below_d (Ext) A' T' A' t' s') :
    hit X t' := by
  have hs := Prefix.fiber_member Z ord step reg gen va gb hx sx
  apply Prefix.fiber_regular Z ord step big reg gen va vt gb hx ts.1
  intro v hv h
  exact ⟨s',sx,v,below_refl_l oa hv (proper ez hv),oa.trans v t' s' hv ts.1 hs h ts.2.2⟩

include ord step big reg alg gen va vt gb oa in
theoremₛ section_inter (hx : M.mem X D) (hy : M.mem Y D)
    (meet : BooleanZF.Meet_d pairs D V X Y L) (s : (Ext).Domain) :
    hit L s ↔ hit X s ∧ hit Y s := by
  have inter := ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d hx hy meet
  constructor
  · rintro ⟨x,p,u,xl,gp,xp,vu⟩
    obtain ⟨xx,xy⟩ := (inter x).mp xl
    exact ⟨⟨x,p,u,xx,gp,xp,vu⟩,x,p,u,xy,gp,xp,vu⟩
  rintro ⟨sx,sy⟩
  have sa := Prefix.fiber_member Z ord step reg gen va gb hx sx
  obtain_dep ⟨x,p,u,xx,gp,xp,vu⟩ := sx
  obtain_dep ⟨y,q,v,yy,gq,yq,vv⟩ := sy
  have ax := (reg.1 _).mp hx
  have ay := (reg.1 _).mp hy
  have xc := (ax.1 _ xx).1
  have yc := (ay.1 _ yy).1
  obtain_dep ⟨j,r,h,jr,gr,value,jx,jy⟩ := two_step_common_l ord zf gen step big va vt
    xc yc xp yq gp gq vu vv sa (oa.refl _ sa) (oa.refl _ sa)
  exact ⟨j,r,h,(inter j).mpr ⟨ax.2.1 _ _ xc jx xx,ay.2.1 _ _ yc jy yy⟩,gr,jr,value⟩

include ord step big reg gen va vt gb oa in
theoremₛ principal_hits (pr : Rpr_d C S C x X) (xp : KPair_d M x p s)
    (gp : Ω p) (vs : Qval_d M B R B Ω s s') (loc : Rpr_d A' T' A' s' Y') (t : (Ext).Domain) :
    hit X t ↔ (Ext).mem t Y' := by
  have hx := (reg.1 _).mpr pr.1
  have xc := (pr.1.1 _ pr.2.1).1
  have hs := (loc.1.1 _ loc.2.1).1
  obtainₛ U,cut := ⟪y ∈ C | entry_sat_l(y,x,S)⟫
  have dense y (xy : M.mem y X) : Dense_d M C S C (fun v => M.mem v U) y := by
    intro u uy
    obtain_dep ⟨v,vu,vx⟩ := pr.dense_l zf big xy u uy
    exact ⟨v,vu,(cut _).mpr ⟨vu.1,vx⟩⟩
  constructor
  · intro xt
    have ht := Prefix.fiber_member Z ord step reg gen va gb hx xt
    apply loc.1.2.2 t ht (proper ez ht)
    intro v vt'
    obtain_dep ⟨u,uv,y,q,a,yu,gq,yq,au⟩ := section_dense Z ord step big gen va vt gb
      (hit_lower Z ord step big reg gen va vt gb oa hx xt vt')
      (fun _ h => (pr.1.1 _ h).1) dense
    obtain ⟨yc,yx⟩ := (cut _).mp yu
    have rel := ((two_step_le_l step yc xc yq xp).mp yx).2
    have us := (rel_force_truth_l ord zf gen au vs vt).mp ⟨q,gq,rel⟩
    exact ⟨u,uv,loc.1.2.1 _ _ hs ⟨uv.1,uv.2.1,us⟩ loc.2.1⟩
  intro ty
  apply Prefix.fiber_regular Z ord step big reg gen va vt gb hx (loc.1.1 _ ty).1
  intro v hv h
  exact ⟨s',⟨x,p,s,pr.2.1,gp,xp,vs⟩,
    loc.dense_l (ZFC.models_zf_l ez) oa ty v ⟨hv,proper ez hv,h⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
