import Formalizations.UniversalNull.ColumnRules
import Formalizations.UniversalNull.ProductStage

/-! Evaluating a relative product on a prescribed pair of columns. Only the first column needs a projection. The second may fail to preserve infinite joins. -/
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
open Support
variable {R₁ z₁ Λ Θ J₀ J₁ U₀ U₁ u₂ : M.Domain}
    (op : Cond_order_d M P W P)
    (alg : Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (left : Projection_d pairs C S P W f) (sec : Section_d pairs C S P W f I)
    (qbase : Cba_d pairs A₁ R₁ z₁) (qpos : PositivePart_d M A₁ R₁ z₁ Q N)
    (side : Projection_d pairs Q N P W k) (sct : Section_d pairs Q N P W k K)
    (stage : ProductStage_d pairs P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G)
    (big : Cba_d pairs Y L o) (pos : PositiveCarrier_d pairs Y L o D V b)
    (one : Bh_d pairs A R z Y L o μ) (two : Bh_d pairs A₁ R₁ z₁ Y L o ν)
    (pr : Projection_d pairs D V C S u) (sc : Section_d pairs D V C S u U)
    (col : ∀ x y, ent x y U ↔ M.mem x C ∧ ent x y μ)
    (same : ∀ i x q y, ent i x I → ent i q K → ent x y μ → ent q y ν)

include op sec qbase qpos side sct big pos two sc col same in
theoremₛ joint_project (qi : ent q i k) (qd : ent q d ν) (hr : M.mem r D)
    (rd : ent r d L) (rx : ent r x u) (xs : ent x s f) : ent s i W := by
  have hi := side.1.output_mem_of_pairMember qi
  obtain_dep ⟨a,ha,ia⟩ := sec.1.2.2 _ hi
  obtain_dep ⟨e,he,ie⟩ := sct.1.2.2 _ hi
  obtain_dep ⟨y,hy,ay⟩ := sc.1.2.2 _ ha
  have ey := same _ _ _ _ ia ie ((col _ _).mp ay).2
  have qe := ((qpos.2 _ _).mp ((sct.2.2 _ _ _ _ qi ie).mpr (op.refl _ hi))).2.2
  have dy := two.mono_l pairs qbase.toBoolean_d big.toBoolean_d qd ey qe
  have ry := big.order.trans _ _ _ ((pos.1.1 _).mp hr).1 (two.function.output_mem_of_pairMember qd)
    ((pos.1.1 _).mp hy).1 rd dy
  exact (sec.2.2 _ _ _ _ xs ia).mp
    ((sc.2.2 _ _ _ _ rx ay).mp ((pos.1.2 _ _).mpr ⟨hr,hy,ry⟩))

include op alg part left sec qbase qpos side sct stage big pos one two pr sc col same in
theoremₛ product_evaluation :
    ∃ t, Bh_d pairs B H o Y L o t ∧
      (∀ x y p, ent x y h → ent x p μ → ent y p t) ∧
      ∀ q d v, ent q d g → ent q v ν → ent d v t := by
  obtain_dep ⟨_,_,_,_,opened,⟨a,ah,_,pa,sa,la⟩,⟨c,ch,_,_,sb,lb⟩,tiles,_⟩ := stage
  have ba := opened.2.1
  have pe := opened.2.2.1
  apply join_columns Z ba big pos alg ah.toBh_d one a.1.2 qbase ch.toBh_d two c.1.2
  intro x q y d p v r xy xp qd qv hp hv hr rp rv m meet
  have hx := (part.1 x).mpr ⟨one.function.input_mem_of_pairMember xp,by
    intro eq
    subst x
    exact ((pos.1.1 _).mp hp).2 (one.function.1.2 _ _ _ xp one.zero)⟩
  have hq := (qpos.1 q).mpr ⟨two.function.input_mem_of_pairMember qv,by
    intro eq
    subst q
    exact ((pos.1.1 _).mp hv).2 (two.function.1.2 _ _ _ qv two.zero)⟩
  obtain_dep ⟨i,_,xi⟩ := left.1.2.2 _ hx
  obtain_dep ⟨a',_,qa⟩ := side.1.2.2 _ hq
  obtain_dep ⟨t,ht,rt⟩ := pr.1.2.2 _ hr
  obtain_dep ⟨s,hs,ts⟩ := left.1.2.2 _ ht
  have tx := (sc.2.2 _ _ _ _ rt ((col _ _).mpr ⟨hx,xp⟩)).mp rp
  have si := left.2.2.1 _ _ _ _ ts xi tx
  have sq := joint_project Z op sec qbase qpos side sct big pos two sc col same
    qa qv hr ((pos.1.2 _ _).mp rv).2.2 rt ts
  exact tile_nonzero Z pa sa sb ba pe tiles xi qa hs si sq
    ((la _ _).mpr ⟨hx,xy⟩) ((lb _ _).mpr ⟨hq,qd⟩) meet

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
