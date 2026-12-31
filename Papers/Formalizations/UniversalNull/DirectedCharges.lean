import Formalizations.UniversalNull.CarriesAt
import Formalizations.UniversalNull.DirectedRates
import Formalizations.UniversalNull.PatchFilter

/-! Weak charges with compatible real values on a directed family have a common extension. Neither the entries nor their union are required to have dense positive support. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open Samples.Mesh
variable (alg : Boolean_d pairs A R z)
    (values : ∀ H, M.mem H I → ∀ x r, ent x r H → UnitReal_d pairs w r)
    (ne : ∃ H, M.mem H I)
    (dir : ∀ H K, M.mem H I → M.mem K I → ∃ L, M.mem L I ∧ Continues_d M H L ∧ Continues_d M K L)
    (charts : ∀ H, M.mem H I → ∃ f, Charge_d pairs w A R z f ∧ Continues_d M H f)
    (un : ∀ x, M.mem x G ↔ ∃ H, M.mem H I ∧ M.mem x H)

include hw values ne dir charts un in
theoremₛ simultaneous_charge (fe : fin E) :
    ∃ f, Charge_d pairs w A R z f ∧
      ∀ x, M.mem x E → ∀ r, ent x r G → ∃ s, ent x s f ∧ ValueEq_d M r s := by
  obtainₛ P,pw := ⟪𝒫(E)⟫
  obtainₛ B,cut := ⟪U ∈ P | ∃ H ∈ I, ∀ x ∈ U, ∀ r, entry_sat_l(x,r,G) →
    ∃ s, entry_sat_l(x,s,H) ∧ valueEq_sat_l(r,s)⟫
  have matchone x (H : M.Domain) (hi : M.mem H I) (s) (xs : ent x s H)
      (r) (xr : ent x r G) : ValueEq_d M r s := by
    obtain_dep ⟨p,key,pg⟩ := xr
    obtain_dep ⟨K,ki,pk⟩ := (un _).mp pg
    obtain_dep ⟨L,li,hl,kl⟩ := dir _ _ hi ki
    obtain_dep ⟨f,ch,lf⟩ := charts _ li
    obtain_dep ⟨a,xa,ra⟩ := kl _ _ ⟨p,key,pk⟩
    obtain_dep ⟨b,xb,sb⟩ := hl _ _ xs
    obtain_dep ⟨d,xd,ad⟩ := lf _ _ xa
    obtain_dep ⟨e,xe,be⟩ := lf _ _ xb
    obtain_dep ⟨_,_,ff⟩ := ch.1
    have eq := ff.1.2 _ _ _ xd xe
    subst e
    have hr := values K ki x r ⟨p,key,pk⟩
    have hs := values H hi x s xs
    have hd := (ch.2.1 _ _ xd).1
    exact value_agreement Z hr hd hs
      (value_agreement Z hr (values _ li _ _ xa) hd ra ad hw)
      (value_agreement Z hd (values _ li _ _ xb) hs ⟨be.2,be.1⟩ ⟨sb.2,sb.1⟩ hw) hw
  have ok : ∃ H, M.mem H I ∧ ∀ x, M.mem x E → ∀ r, ent x r G →
      ∃ s, ent x s H ∧ ValueEq_d M r s := by
    apply finite_requirements Z hw fe pw cut
    · intro K empty
      exact ⟨ne.choose,ne.choose_spec,fun _ h => (empty _ h).elim⟩
    intro K i T _ _ old ins
    obtain_dep ⟨H,hi,prev⟩ := old
    by_cases inh : ∃ r, ent i r G
    · obtain_dep ⟨r,p,key,pg⟩ := inh
      obtain_dep ⟨J,ji,pj⟩ := (un _).mp pg
      obtain_dep ⟨L,li,hl,jl⟩ := dir _ _ hi ji
      refine ⟨L,li,?_⟩
      intro x hx s xs
      rcases (ins _).mp hx with xk | eqi
      · obtain_dep ⟨a,xa,_⟩ := prev _ xk _ xs
        obtain_dep ⟨b,xb,_⟩ := hl _ _ xa
        exact ⟨b,xb,matchone _ _ li _ xb _ xs⟩
      subst x
      obtain_dep ⟨a,xa,_⟩ := jl i r ⟨p,key,pj⟩
      exact ⟨a,xa,matchone _ _ li _ xa _ xs⟩
    refine ⟨H,hi,?_⟩
    intro x hx r xr
    exact prev _ (((ins _).mp hx).resolve_right fun eq => inh ⟨r,eq ▸ xr⟩) _ xr
  obtain_dep ⟨H,hi,prev⟩ := ok
  obtain_dep ⟨f,ch,hf⟩ := charts _ hi
  refine ⟨f,ch,?_⟩
  intro x hx r xr
  obtain_dep ⟨a,xa,ra⟩ := prev _ hx _ xr
  obtain_dep ⟨s,xs,as'⟩ := hf _ _ xa
  exact ⟨s,xs,value_agreement Z (real_union Z values un xr) (values _ hi _ _ xa)
    (ch.2.1 _ _ xs).1 ra as' hw⟩

include hw alg values ne dir charts in
theoremₛ directed_charges :
    ∃ f, Charge_d pairs w A R z f ∧ ∀ H, M.mem H I → Continues_d M H f := by
  obtainₛ G,un := ⟪⋃I⟫
  obtain_dep ⟨J,F,all⟩ := Samples.copies Z w A R z
  obtainₛ N,space := ⟪D ∈ 𝒫(J) | finite_sat_l(w,D) ∧ ∃ j, j ∈ D⟫ using pairs
  have meets E (fe : fin E) m (hm : M.mem m w) :
      ∃ T, M.mem T N ∧ Patch_d pairs w G F E m T := by
    obtain_dep ⟨g,ch,ok⟩ := simultaneous_charge Z hw values ne dir charts un fe
    obtain_dep ⟨T,tn,test⟩ := charge_trial_mesh Z hw alg ch all.1 (by
      intro a _ r ar yes
      obtain_dep ⟨U,st,au,_⟩ := witness_hit Z hw alg ch ⟨r,ar,yes⟩
      exact ⟨U,au,fun l hl j => all.2 l hl _ st j⟩) (I := N) space fe hm
    refine ⟨T,tn,?_⟩
    intro x hx r xr
    obtain_dep ⟨s,xs,rs⟩ := ok _ hx _ xr
    exact ⟨s,(ch.2.1 _ _ xs).1,rs,fun n hn k l => test x hx
      (ch.1.choose_spec.2.input_mem_of_pairMember xs) n hn _ k l xs⟩
  obtain_dep ⟨L,tr,filter⟩ := patch_filter Z hw meets (J := J) space
  obtain_dep ⟨H,ultra,sub⟩ := FilterZF.uf_extend_l Z hw tr.2.1 tr.2.2
  have th : Trials_d pairs w J N H := ⟨tr.1,ultra.1,ultra.2.1⟩
  obtain_dep ⟨f,price,lim,_⟩ := panel_charge Z hw alg all.1 th ultra
  obtain_dep ⟨_,_,ff⟩ := price.1
  refine ⟨f,price,?_⟩
  intro U ui x r xr
  obtain_dep ⟨g,ch,keep⟩ := charts U ui
  obtain_dep ⟨s,xs,_⟩ := keep _ _ xr
  obtain_dep ⟨t,_,xt⟩ := ff.2.2 _ (ch.1.choose_spec.2.input_mem_of_pairMember xs)
  have real := values _ ui x r xr
  obtain_dep ⟨p,key,pu⟩ := xr
  exact ⟨t,xt,patch_limit Z hw real tr filter ultra sub
    ⟨p,key,(un _).mpr ⟨U,ui,pu⟩⟩ (lim _ _ xt)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
