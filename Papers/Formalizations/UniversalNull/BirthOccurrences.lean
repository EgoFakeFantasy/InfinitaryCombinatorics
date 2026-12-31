import Formalizations.UniversalNull.BirthDense
import Formalizations.UniversalNull.RegularOccurrence

/-! The sampled map of the original petal, with its dense-set and old-input properties, in the ground model of the relative forest. -/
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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (ord : Cond_order_d M e J e) (names : FactorNames_d M e J A T t)
    (step : Two_step_d M e J e d A T N C K) (dst : Cond_order_d M C K C)
    (ro : Regular_d M C K D V z)
    (eval : Evaluates_d M w P e J d A C D L Λ) (hk : M.mem k w)
variable (mark : MarkRelation_d M v O b k P s B W e J μ)
variable (reads : StageReads M w P s R v O b B W e J) (os : Cond_order_d M s R s)
    (table : BirthTable_d pairs w P s R v O b B W e J d A L C H)
variable (top : ∀ p, M.mem p e → ent p d J) (pool : Name_pool_d M e A t N)
    (ck : Check_d M d w L) (dom : ∀ p q, ent p q J → M.mem p e)

include hw py ord names step reads os table ck in
theoremₛ birth_compatible (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hp : M.mem p s) (hq : M.mem q s)
    (px : ent p x H) (qy : ent q y H) (cmp : Cmp_d M C K C x y) :
    Cmp_d M s R s p q := by
  obtain_dep ⟨_,hx,r,t',U,u,xr,cl,cu,rect,_,k,hk,i,hi,ip,read⟩ := (table _ _).mp px
  obtain_dep ⟨_,hy,r',g,X,l,yr,cl',cx,rect',_,k',hk',j,hj,jq,read'⟩ := (table _ _).mp qy
  obtain_dep ⟨z,hz,zr,zr',a,au,ax⟩ := common_rectangle Z ord names step ck enum onto hx hy xr cl cu
    rect yr cl' cx rect' cmp
  obtain_dep ⟨b₀,hb,b₀a,hit⟩ := read a au
  obtain_dep ⟨b₁,hb',b₁a,hit'⟩ := read' a ax
  obtain ⟨rfl,rfl⟩ := Prefix.unary_decode Z hw py hk hk' hb hb' b₀a b₁a
  obtain_dep ⟨Δ,gen,gz⟩ := internal_generic_l ord enum onto hz (proper Z hz)
  have gr := gen.upward z r gz ((two_step_mem_l step xr).mp hx).2.1.1 zr
  have gr' := gen.upward z r' gz ((two_step_mem_l step yr).mp hy).2.1.1 zr'
  obtain_dep ⟨μ,mark⟩ := mark_relation Z v O b k P s B W e J
  obtain_dep ⟨c,hc,ci,cj⟩ := ((reads _ hk _ mark).2 _ gen).2 _ hb _ _ hi hj
    (settled_seen Z mark gen hb hi gr hit) (settled_seen Z mark gen hb hj gr' hit')
  exact ⟨c,⟨hc,proper Z hc,os.trans _ _ _ hc hi hp ci ip⟩,os.trans _ _ _ hc hj hq cj jq⟩

include hw py ord names step reads os table dst top pool ck dom in
theoremₛ birth_occurrences (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Occurrences_d M s R C K H := by
  refine ⟨fun _ h => birth_nonempty Z hw py ord names step reads os table top pool ck enum onto h,
    fun _ hp _ hq pq _ _ => birth_up Z os table hp hq pq,
    fun _ hp _ hq _ _ _ _ => birth_compatible Z hw py ord names step reads os table ck enum onto hp hq,?_⟩
  exact fun _ ed _ hx => birth_dense Z hw py ord names step dst reads os table ck dom enum onto ed hx

include hw py ord names step reads os dst top pool eval dom ro hk mark in
theoremₛ sampled_map (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (column : ∀ r X, ent r X Φ → ∀ x, M.mem x X → ∀ p h, KPair_d M x p h → Cmp_d M e J e p r) :
    ∃ H Ψ, BirthTable_d pairs w P s R v O b B W e J d A L C H ∧
      Occurrences_d M s R C K H ∧ fn Ψ s D ∧
      (∀ q Y, ent q Y Ψ ↔ M.mem q s ∧ EventClosure_d M C K H q Y) ∧
      Reg_map_d M s R s D V z Ψ ∧ SampleSupport_d pairs w P μ s R e J k D V z Φ Ψ Λ := by
  obtain_dep ⟨H,table⟩ := birth_table Z w P s R v O b B W e J d A L C
  have occ := birth_occurrences Z hw py ord names step dst reads os table top pool eval.1 dom enum onto
  obtain_dep ⟨Ψ,ff,read,support⟩ :=
    birth_events Z hw py ord names step dst ro eval hk mark table column enum onto
  exact ⟨H,Ψ,table,occ,ff,read,occurrence_regular Z dst ro occ ff read,support⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
