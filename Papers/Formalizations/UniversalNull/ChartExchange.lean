import Formalizations.UniversalNull.TwoInputsRigid

/-! The same change on each coordinate commutes with the interchange on the whole random completion. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
open Prefix Compression
variable {I₀ J₀ h₀ h₂ Λ g₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ)
    (mask : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)
    (mask₂ : MaskColumn_d pairs w P N I₀ Λ I J b₂ t₂ C₂ S₂ D₂ h₂)
variable (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (flip : ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s)
variable {χ χ₂ χ₃ : M.Domain}
    (chart : RealizesChange_d pairs w P U m)
    (act : InputChange_d pairs P D V z Φ Ψ m r₀ χ)
    (act₂ : InputChange_d pairs P D₂ V₂ z Φ₂ Ψ₂ m r₁ χ₂)
    (idle₂ : ∀ x y, ent x y j → ent y y χ₂)
variable (second : Cbh_d pairs D₂ V₂ z D₂ V₂ z χ₃)
    (comm : ∀ p q a d, ent p q χ → ent p a j → ent q d j → ent a d χ₃)
    (idle : ∀ p a, ent p a g → ent a a χ₃)
    (fresh : ∀ p q a d, ent p q χ → ent p a g → ent q d g → ent a d χ₂)

variable {χ' χ₂' χ₃' m' r₀' r₁' : M.Domain}
    (act' : InputChange_d pairs P D V z Φ Ψ m' r₀' χ')
    (act₂' : InputChange_d pairs P D₂ V₂ z Φ₂ Ψ₂ m' r₁' χ₂')
    (idle₂' : ∀ x y, ent x y j → ent y y χ₂')
    (second' : Cbh_d pairs D₂ V₂ z D₂ V₂ z χ₃')
    (comm' : ∀ p q a d, ent p q χ' → ent p a j → ent q d j → ent a d χ₃')
    (idle' : ∀ p a, ent p a g → ent a a χ₃')
    (fresh' : ∀ p q a d, ent p q χ' → ent p a g → ent q d g → ent a d χ₂')

include hw py onto stage part stage₂ cols path sw flip act act₂ idle₂ second comm idle fresh
  act' act₂' idle₂' second' comm' idle' fresh' in
theoremₛ mixed_chart_exchange :
    ∀ x y p q a b, ent x y s → ent x p χ₂ → ent p a χ₃' → ent y q χ₂' → ent q b χ₃ → ent a b s := by
  obtain_dep ⟨l,fl,cl⟩ := compose_graph Z act₂.1 second'
  obtain_dep ⟨r,fr,cr⟩ := compose_graph Z act₂'.1 second
  have fh := compose_complete Z act₂.1 second' cl fl
  have rh := compose_complete Z act₂'.1 second cr fr
  obtain_dep ⟨u,fu,cu⟩ := compose_graph Z sw rh
  obtain_dep ⟨v,fv,cv⟩ := compose_graph Z fh sw
  have sq p (hp : M.mem p D) : ∃ a b c d, ent p a j ∧ ent p b g ∧
      ent a d u ∧ ent a d v ∧ ent b c u ∧ ent b c v := by
    obtain_dep ⟨q,hq,pq⟩ := act.1.function.2.2 _ hp
    obtain_dep ⟨t,ht,pt⟩ := act'.1.function.2.2 _ hp
    obtain_dep ⟨a,_,pa⟩ := cols.2.1.function.2.2 _ hp
    obtain_dep ⟨b,_,pb⟩ := path.1.function.2.2 _ hp
    obtain_dep ⟨c,_,qc⟩ := cols.2.1.function.2.2 _ hq
    obtain_dep ⟨d,_,td⟩ := path.1.function.2.2 _ ht
    obtain_dep ⟨i,_,ti⟩ := cols.2.1.function.2.2 _ ht
    obtain_dep ⟨k,_,qk⟩ := path.1.function.2.2 _ hq
    have ai := (cl _ _).mpr ⟨_,idle₂ _ _ pa,comm' _ _ _ _ pt pa ti⟩
    have bk := (cl _ _).mpr ⟨_,fresh _ _ _ _ pq pb qk,idle' _ _ qk⟩
    have ac := (cr _ _).mpr ⟨_,idle₂' _ _ pa,comm _ _ _ _ pq pa qc⟩
    have bd := (cr _ _).mpr ⟨_,fresh' _ _ _ _ pt pb td,idle _ _ td⟩
    have ba := flip _ _ _ pb pa
    exact ⟨a,b,c,d,pa,pb,(cu _ _).mpr ⟨_,ba.2,bd⟩,(cv _ _).mpr ⟨_,ai,(flip _ _ _ td ti).2⟩,
      (cu _ _).mpr ⟨_,ba.1,ac⟩,(cv _ _).mpr ⟨_,bk,(flip _ _ _ qk qc).1⟩⟩
  have eq : u = v := by
    apply two_inputs_rigid Z hw py enum onto stage part stage₂ cols path
      (compose_complete Z sw rh cu fu) (compose_complete Z fh sw cv fv)
    · intro p a r pa ar
      obtain_dep ⟨a',_,_,_,pa',_,au,av,_⟩ := sq _ (cols.2.1.function.input_mem_of_pairMember pa)
      obtain rfl := cols.2.1.function.1.2 _ _ _ pa' pa
      exact fu.1.2 _ _ _ au ar ▸ av
    intro p b r pb br
    obtain_dep ⟨_,b',_,_,_,pb',_,_,bu,bv⟩ := sq _ (path.1.function.input_mem_of_pairMember pb)
    obtain rfl := path.1.function.1.2 _ _ _ pb' pb
    exact fu.1.2 _ _ _ bu br ▸ bv
  subst v
  intro x y p q a b xy xp pa yq qb
  obtain_dep ⟨a',xa',ab⟩ := (cv x b).mp ((cu _ _).mpr ⟨_,xy,(cr _ _).mpr ⟨_,yq,qb⟩⟩)
  exact fl.1.2 _ _ _ xa' ((cl _ _).mpr ⟨_,xp,pa⟩) ▸ ab

include hw py onto stage part stage₂ cols path sw flip act act₂ idle₂ second comm idle fresh in
theoremₛ chart_exchange :
    ∀ x y p q a b, ent x y s → ent x p χ₂ → ent p a χ₃ → ent y q χ₂ → ent q b χ₃ → ent a b s := by
  exact mixed_chart_exchange Z hw py enum onto stage part stage₂ cols path sw flip act act₂ idle₂
    second comm idle fresh act act₂ idle₂ second comm idle fresh

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
