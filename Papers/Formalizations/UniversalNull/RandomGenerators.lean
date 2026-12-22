import Formalizations.UniversalNull.MaskSeparation
import Formalizations.UniversalNull.CoinCountable
import Formalizations.UniversalNull.FairProbability
import Formalizations.UniversalNull.ChargeBoolean

/-! Clopen classes generate the full measure algebra by ground-model Borel induction. Countable unions use the existing quotient supremum theorem. -/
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
open Forest Insertion RandomInput Compression BooleanZF Birth Samples Samples.Disintegration
variable (rand : Full_d pairs w P D R) (reg : Forest.Regular_d M D R B S z)
    (alg : Cba_d pairs B S z)
local_alias "bor" => Borel_d pairs w P
local_alias "rep" => RandomInput.Represents_d pairs w P D
local_alias "cl" => Clopen_d M w P
variable (old : Old_d pairs B S z H)
    (containsClopens : ∀ X, cl X → ∀ x, M.mem x B → rep X x → M.mem x H)

include hw rand reg alg in
theoremₛ event_negation (xa : M.mem a B) (yb : M.mem b B)
    (mx : Meas_d pairs w P X) (diff : ∀ x, M.mem x Y ↔ M.mem x P ∧ ¬ M.mem x X)
    (xr : rep X a) (yr : rep Y b) : Imp_d pairs B S a z b := by
  obtain ⟨dis,join⟩ := complement_classes Z hw rand reg alg xa yb mx diff xr yr
  obtain_dep ⟨u,neg⟩ := alg.imp _ _ xa alg.bot_mem
  have bu := (neg.adjoint_l pairs alg.order yb (meet_comm_d pairs dis)).mpr
    (alg.order.refl _ alg.bot_mem)
  have ub : ent u b S := by
    apply states_test Z hw alg.toBoolean_d neg.1 yb
    intro U st uv
    have ud := (reg.2.2 _ _).mpr ⟨neg.1,join.1,fun _ h => (((reg.1 _).mp neg.1).1 _ h).1⟩
    have dv := st.2.1 _ uv _ join.1 ud
    exact ((state_join Z (Forest.finitary Z alg) st xa yb join).mp dv).resolve_left
      ((st.2.2.2 _ xa _ neg).mp uv)
  exact (alg.order.antisymm _ _ neg.1 yb ub bu) ▸ neg

include hw rand reg old in
theoremₛ countable_events (cnt : card F w) (un : M.IsUnionOf U F)
    (good : ∀ X, M.mem X F → bor X ∧ ∀ x, M.mem x B → rep X x → M.mem x H)
    (wb : M.mem W B) (uw : rep U W) : M.mem W H := by
  obtainₛ I,read := ⟪a ∈ B | ∃ X ∈ F, RandomInput.represents_sat_l(w,P,D,X,a)⟫ using pairs
  have sup := Laws.coin_sup Z hw rand reg cnt un (fun X h => (good X h).1) wb uw read
  apply old.2.1 _ _ _ sup
  intro a ai
  obtain ⟨ab,X,xf,xa⟩ := (read _).mp ai
  exact (good _ xf).2 _ ab xa

include hw rand reg old containsClopens in
theoremₛ open_events (op : CantorMass.Open_d M w P X)
    (xb : M.mem x B) (xr : rep X x) : M.mem x H := by
  obtain_dep ⟨L,read⟩ := CantorMass.book Z w P
  obtainₛ F,cut := ⟪C ∈ L | C ⊆ X⟫
  have small := CantorMass.trans Z (CantorMass.inc Z (fun _ cf => ((cut _).mp cf).1))
    (countable_book Z hw rand.2.1.1 read)
  refine countable_events Z hw rand reg old small ?_ ?_ xb xr
  · intro a
    constructor
    · intro ax
      obtain ⟨n,hn,inside⟩ := op.2 _ ax
      obtain_dep ⟨C,cyl⟩ := tube Z P n a
      refine ⟨C,(cut _).mpr ⟨(read _).mpr (clopen_tube hn cyl),?_⟩,
        (cyl _).mpr ⟨op.1 _ ax,agree_self _ _⟩⟩
      intro b bc
      exact inside b ((cyl _).mp bc).1 ((cyl _).mp bc).2
    rintro ⟨C,cf,ac⟩
    exact ((cut _).mp cf).2 _ ac
  intro C cf
  have cc := (read _).mp ((cut _).mp cf).1
  exact ⟨Laws.borel_open Z (open_of_clopen cc),containsClopens _ cc⟩

include hw rand reg alg old containsClopens in
theoremₛ random_generators : M.MemberSubset B H := by
  intro x xb
  obtain_dep ⟨X,bx,xr⟩ := borel_represents Z hw rand ((reg.1 _).mp xb)
  obtainₛ Q,powQ := ⟪𝒫(P)⟫
  obtainₛ K,read := ⟪Y ∈ Q | borel_sat_l(w,P,Y) ∧
    ∀ y ∈ B, RandomInput.represents_sat_l(w,P,D,Y,y) → y ∈ H⟫ using pairs
  suffices h : M.mem X K from ((read _).mp h).2.2 x xb xr
  apply bx.2
  refine ⟨?_,?_,?_⟩
  · intro Y op
    exact (read _).mpr ⟨(powQ _).mpr op.1,Laws.borel_open Z op,
      fun _ => open_events Z hw rand reg old containsClopens op⟩
  · intro Y yk U diff
    obtain ⟨_,by',good⟩ := (read Y).mp yk
    have bu := Laws.borel_comp Z by' diff
    refine (read U).mpr ⟨(powQ _).mpr bu.1,bu,?_⟩
    intro a ab ua
    have my := measurable Z hw rand.2.1.1 by'
    obtain_dep ⟨b,op,yb⟩ := event_of_meas Z hw rand my
    have bb := (reg.1 _).mpr op
    exact old.2.2.2 b (good _ bb yb) _ (event_negation Z hw rand reg alg bb ab my diff yb ua)
  intro F sub cnt U un
  have good X (h : M.mem X F) := ((read _).mp (sub X h)).2
  have bu := Laws.borel_union Z cnt (fun Y h => (good Y h).1) un
  exact (read U).mpr ⟨(powQ _).mpr bu.1,bu,fun _ => countable_events Z hw rand reg old cnt un good⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
