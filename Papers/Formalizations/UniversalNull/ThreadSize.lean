import Formalizations.UniversalNull.SmallCompletion
import Formalizations.UniversalNull.ThreadLeg
import Formalizations.UniversalNull.OpenPart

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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2

include hw line in
theoremₛ small_threads (lim : ThreadLimit_d pairs θ E A X R) (ia : M.IsInfiniteCardinal pairs w a) (size : card θ a)
    (small : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → card D a) : card X a := by
  obtainₛ P,power := ⟪𝒫(X)⟫
  obtainₛ f,ff,read := ⟪i ∈ θ ↦ W ∈ P | ∀ x, x ∈ W ↔ x ∈ X ∧
    ∃ p, pointAt_sat_l(E,i,p) ∧ stageThread_sat_l(θ,A,i,p,x)⟫ using pairs
  case total =>
    intro i hi
    let I₀ : kpair_convention_l.Interpretation M := pairs
    obtainₛ W,w := ⟪x ∈ X | ∃ p, pointAt_sat_l(E,i,p) ∧ stageThread_sat_l(θ,A,i,p,x)⟫
    exact ⟨W,w⟩
  case unique => exact fun _ _ U V l r => Z.1.eq_of_same_members _ _ fun x => (l x).trans (r x).symm
  case bound => exact fun _ W _ l => (power _).mpr (fun _ h => ((l _).mp h).1)
  obtainₛ Q,ran := ⟪ranₛ(f)⟫ via ff.1, ff.2.1
  have cover x : M.mem x X ↔ ∃ W, M.mem W Q ∧ M.mem x W := by
    constructor
    · intro hx
      obtain_dep ⟨i,hi,p,hp,tx⟩ := (lim.1 _).mp hx
      obtain_dep ⟨W,_,iw⟩ := ff.2.2 _ hi
      exact ⟨W,(ran _).mpr ⟨i,iw⟩,(((read _ _).mp iw).2 _).mpr ⟨hx,p,hp,tx⟩⟩
    rintro ⟨W,hw',xw⟩
    obtain_dep ⟨_,iw⟩ := (ran _).mp hw'
    exact (power _).mp (ff.output_mem_of_pairMember iw) _ xw
  refine ZFC.infinite_union_l pairs Z hw ia (CantorMass.trans Z (family_size Z ff ran) size) cover ?_
  intro W hw'
  obtain_dep ⟨i,iw⟩ := (ran _).mp hw'
  have hi := ff.input_mem_of_pairMember iw
  obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
  obtain_dep ⟨L,l⟩ := thread_leg Z line lim hi
  obtain_dep ⟨_,_,sec⟩ := leg_section Z line lim hi e l
  refine CantorMass.trans Z (family_size Z sec.1 ?_) (small _ hi _ _ e)
  intro x
  refine (((read _ _).mp iw).2 _).trans ?_
  exact ⟨fun ⟨_,p,hp,t⟩ => ⟨p,(l.2 _ _).mpr ⟨hp,t⟩⟩,
    fun ⟨p,px⟩ => ⟨sec.1.output_mem_of_pairMember px,p,(l.2 _ _).mp px⟩⟩

include hw in
theoremₛ small_open_part (sa : Ground.Level_d pairs w a) (sc : card C a)
    (stage : OpenPart_d pairs C S A R z U T F) (price : OrderPrice_d pairs w C S) : card A a := by
  obtain_dep ⟨B,V,o,f,reg,alg,pf⟩ := price
  obtain rfl := Z.1.eq_of_same_members A B fun x => (stage.1.1 x).trans (reg.1 x).symm
  obtain rfl := Z.1.eq_of_same_members z o fun x =>
    ⟨fun h => (stage.1.2.1 _ h).elim,fun h => (reg.2.1 _ h).elim⟩
  have ff := stage.2.2.2.1
  obtainₛ E,ran := ⟪ranₛ(F)⟫ via ff.1, ff.2.1
  have sub : M.MemberSubset E A := by
    intro x hx
    obtain_dep ⟨_,px⟩ := (ran _).mp hx
    exact ((stage.2.2.1.1 _).mp (ff.output_mem_of_pairMember px)).1
  refine small_completion Z hw alg sub ?_ (probability_ccc Z hw alg pf) sa
    (CantorMass.trans Z (family_size Z ff ran) sc)
  intro x hx nx
  obtain_dep ⟨p,y,py,yx⟩ := open_part_dense Z stage ((stage.2.2.1.1 _).mpr ⟨hx,nx⟩)
  have nz := ((stage.2.2.1.1 _).mp (ff.output_mem_of_pairMember py)).2
  exact ⟨y,(ran _).mpr ⟨p,py⟩,nz,(reg.2.2 _ _).mpr
    ((stage.1.2.2 _ _).mp ((stage.2.2.1.2 _ _).mp yx).2.2)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
