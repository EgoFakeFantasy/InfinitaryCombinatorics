import Formalizations.UniversalNull.DirectedCharges
import Formalizations.UniversalNull.RateSheets

/-! Directed limits of charges on arbitrary Boolean subalgebras in an extension. The target algebra need only have the finite operations. -/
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
open Samples.Average Samples.Mesh
variable (alg : Boolean_d pairs A R z)

include hw in
theoremₛ extend_weak (ba : Boolean_d pairs B S o) (alg : Boolean_d pairs A R z)
    (inc : Inclusion_d pairs B S o A R z h) (ch : Charge_d pairs w B S o g) :
    ∃ f, Charge_d pairs w A R z f ∧ Agrees_d M g h f := by
  obtain_dep ⟨J,I,H,F,tr,pan,_,ultra,eq⟩ := votes_for_charge Z hw ba ch
  obtain_dep ⟨G,pg,keep⟩ := extend_panel Z hw ((boolean_iff Z).mpr ba).1
    ((boolean_iff Z).mpr alg).1 inc pan
  obtain_dep ⟨f,pf,lim,_⟩ := panel_charge Z hw alg pg tr ultra
  obtain_dep ⟨_,_,ff⟩ := pf.1
  obtain_dep ⟨_,v,_,fv,old⟩ := limits_exist Z hw ultra B F
  refine ⟨f,pf,?_⟩
  intro x y r xy xr
  obtain_dep ⟨s,_,ys⟩ := ff.2.2 _ (inc.1.1.output_mem_of_pairMember xy)
  obtain_dep ⟨u,_,xu⟩ := fv.2.2 _ (inc.1.1.input_mem_of_pairMember xy)
  have e := same_limit Z hw tr ultra (old _ _ xu) (lim _ _ ys) (keep x y xy)
  exact ⟨s,ys,e ▸ eq _ _ _ xr (old _ _ xu)⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ChargePiece_d / chargePiece_m (w A R z J H) in M using I₀ :=
  ⟪∃ B S o, finiteBoolean_sat_l(B,S,o) ∧ inclusion_sat_l(B,S,o,A,R,z,J) ∧
     charge_sat_l(w,B,S,o,H)⟫

include hw alg in
theoremₛ assemble_charges
    (nonempty : ∃ J H, ent J H F)
    (src : ∀ J H, ent J H F → ChargePiece_d pairs w A R z J H)
    (upper : ∀ J H L K, ent J H F → ent L K F →
      ∃ U X, ent U X F ∧ SheetExtends_d M J H U X ∧ SheetExtends_d M L K U X) :
    ∃ t, Charge_d pairs w A R z t ∧ ∀ J H, ent J H F → Agrees_d M H J t := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ Q,pr := ⟪A × P⟫ using pairs
  obtainₛ I,cut := ⟪G ∈ 𝒫(Q) | ∃ J H, entry_sat_l(J,H,F) ∧ rateSheet_sat_l(J,H,G)⟫
  have lift J H (jh : ent J H F) : ∃ G, M.mem G I ∧ RateSheet_d M J H G := by
    obtain_dep ⟨_,_,_,_,inc,ch⟩ := src _ _ jh
    obtainₛ G,rule := ⟪u ∈ Q | ∃ a x r, kpair_sat_l(u,x,r) ∧ entry_sat_l(a,x,J) ∧
      entry_sat_l(a,r,H)⟫
    have graph : RateSheet_d M J H G := by
      intro x r
      constructor
      · rintro ⟨u,ur,ug⟩
        obtain_dep ⟨_,a,y,s,key,ay,as'⟩ := (rule _).mp ug
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M ur key
        exact ⟨a,ay,as'⟩
      rintro ⟨a,ax,ar⟩
      obtain_dep ⟨u,key⟩ := (pairs).total x r
      exact ⟨u,key,(rule u).mpr ⟨(pr u).mpr ⟨x,inc.1.1.output_mem_of_pairMember ax,r,
        (space _).mpr (ch.2.1 _ _ ar).1.1,key⟩,a,x,r,key,ax,ar⟩⟩
    exact ⟨G,(cut _).mpr ⟨fun _ h => ((rule _).mp h).1,J,H,jh,graph⟩,graph⟩
  have get G (gi : M.mem G I) := ((cut _).mp gi).2
  have real G (gi : M.mem G I) x r (xr : ent x r G) : UnitReal_d pairs w r := by
    obtain_dep ⟨J,H,jh,sheet⟩ := get _ gi
    obtain_dep ⟨_,_,_,_,_,ch⟩ := src _ _ jh
    obtain_dep ⟨p,_,pr⟩ := (sheet _ _).mp xr
    exact (ch.2.1 _ _ pr).1
  have inh : ∃ G, M.mem G I := by
    obtain_dep ⟨J,H,jh⟩ := nonempty
    obtain_dep ⟨G,gi,_⟩ := lift _ _ jh
    exact ⟨G,gi⟩
  have directed G B (gi : M.mem G I) (bi : M.mem B I) :
      ∃ X, M.mem X I ∧ Continues_d M G X ∧ Continues_d M B X := by
    obtain_dep ⟨J,H,jh,one⟩ := get _ gi
    obtain_dep ⟨L,K,lk,two⟩ := get _ bi
    obtain_dep ⟨U,X,ux,inc₀,inc₁⟩ := upper _ _ _ _ jh lk
    obtain_dep ⟨T,ti,three⟩ := lift _ _ ux
    exact ⟨T,ti,sheet_continue inc₀ one three,sheet_continue inc₁ two three⟩
  have fits G (gi : M.mem G I) : ∃ t, Charge_d pairs w A R z t ∧ Continues_d M G t := by
    obtain_dep ⟨J,H,jh,one⟩ := get _ gi
    obtain_dep ⟨B,S,o,ba,inc,ch⟩ := src _ _ jh
    obtain_dep ⟨t,ct,agree⟩ := extend_weak Z hw ((boolean_iff Z).mp ba) alg inc ch
    refine ⟨t,ct,?_⟩
    intro x r xr
    obtain_dep ⟨a,ax,ar⟩ := (one _ _).mp xr
    exact agree _ _ _ ax ar
  obtain_dep ⟨t,ct,keep⟩ := directed_charges Z hw alg real inh directed fits
  refine ⟨t,ct,?_⟩
  intro J H jh x y r xy xr
  obtain_dep ⟨G,gi,graph⟩ := lift _ _ jh
  exact keep _ gi _ _ ((graph _ _).mpr ⟨x,xy,xr⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
