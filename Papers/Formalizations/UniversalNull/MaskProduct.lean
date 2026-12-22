import Formalizations.UniversalNull.MaskClopens

/-! The intersections of the two ranges form a meet-stable test family. Only the right range is restricted to a specified test family. -/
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
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (src : Cba_d pairs A E z) (dst : Cba_d pairs C V z)
    (left : Cbh_d pairs A E z C V z f) (right : Cbh_d pairs B S z C V z g)
    (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)

include alg in
theoremₛ full_by_negation (neg : Imp_d pairs B S z z b) : Bsup_d pairs B S B b := by
  refine ⟨neg.1,fun x hx => (neg.2 _ hx).mpr ?_,fun _ _ upper => upper _ neg.1⟩
  exact fun _ m => (meet_bounds_d pairs alg.order m).2

include alg src dst left right sub closed top in
theoremₛ mask_product :
    ∃ T, M.MemberSubset T C ∧ StableMeets_d pairs C V T ∧
      (∀ d, M.mem d T → ∃ a b x y, M.mem b Q ∧ ent a x f ∧ ent b y g ∧ Meet_d pairs C V x y d) ∧
      (∀ a x, ent a x f → M.mem x T) ∧
      (∀ b y, M.mem b Q → ent b y g → M.mem y T) ∧
      (∀ x, Bsup_d pairs C V C x → M.mem x T) := by
  obtainₛ T,cut := ⟪d ∈ C | ∃ a b x y, b ∈ Q ∧ entry_sat_l(a,x,f) ∧ entry_sat_l(b,y,g) ∧
    BooleanZF.meet_sat_d(C,V,x,y,d)⟫ using pairs
  have rect {a b x y d} (qb : M.mem b Q) (ax : ent a x f) (by' : ent b y g)
      (m : Meet_d pairs C V x y d) := (cut d).mpr ⟨m.1,a,b,x,y,qb,ax,by',m⟩
  obtain_dep ⟨a,na⟩ := src.imp _ _ src.bot_mem src.bot_mem
  obtain_dep ⟨b,nb⟩ := alg.imp _ _ alg.bot_mem alg.bot_mem
  obtain_dep ⟨x,hx,ax⟩ := left.function.2.2 _ na.1
  obtain_dep ⟨y,hy,by'⟩ := right.function.2.2 _ nb.1
  have qb := top b (full_by_negation Z alg nb)
  have tx := full_by_negation Z dst (left.neg _ _ _ _ left.zero ax na)
  have ty := full_by_negation Z dst (right.neg _ _ _ _ right.zero by' nb)
  have inLeft i l (il : ent i l f) := rect qb il by' (meet_of_le_l pairs dst.order
    (left.function.output_mem_of_pairMember il) hy (ty.2.1 _ (left.function.output_mem_of_pairMember il)))
  refine ⟨T,fun _ h => ((cut _).mp h).1,?_,fun _ h => ((cut _).mp h).2,inLeft,?_,?_⟩
  · intro i hi j hj d meet
    obtain_dep ⟨_,a₀,b₀,x₀,y₀,h₀,l₀,r₀,m₀⟩ := (cut _).mp hi
    obtain_dep ⟨_,a₁,b₁,x₁,y₁,h₁,l₁,r₁,m₁⟩ := (cut _).mp hj
    obtain_dep ⟨p,mp⟩ := src.meet _ _ (left.function.input_mem_of_pairMember l₀)
      (left.function.input_mem_of_pairMember l₁)
    obtain_dep ⟨q,mq⟩ := alg.meet _ _ (sub _ h₀) (sub _ h₁)
    obtain_dep ⟨r,_,pr⟩ := left.function.2.2 _ mp.1
    obtain_dep ⟨s,_,qs⟩ := right.function.2.2 _ mq.1
    have eqr := left.meet _ _ _ _ _ _ l₀ l₁ pr mp
    have eqs := right.meet _ _ _ _ _ _ r₀ r₁ qs mq
    refine rect (closed _ h₀ _ h₁ _ mq) pr qs ⟨meet.1,?_⟩
    intro u hu
    rw [meet.2 _ hu,m₀.2 _ hu,m₁.2 _ hu,eqr.2 _ hu,eqs.2 _ hu]
    exact and_and_and_comm
  · intro i l qi il
    have hl := right.function.output_mem_of_pairMember il
    exact rect qi ax il (meet_comm_d pairs (meet_of_le_l pairs dst.order hl hx (tx.2.1 _ hl)))
  intro i ti
  have eq := dst.order.antisymm _ _ ti.1 hx (tx.2.1 _ ti.1) (ti.2.1 _ hx)
  exact eq.symm ▸ inLeft _ _ ax

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
