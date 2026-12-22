import Formalizations.UniversalNull.TestCapture
import Formalizations.UniversalNull.MatrixValue
import Formalizations.UniversalNull.MissedTruth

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open RandomInput
local_alias "Ext" => extension_l M zf B R B
variable {G' : (target).Domain} (gs : ∀ y, (target).mem y G' ↔ ∃ p, Ω p ∧ ι p = y)

/-- A single test, read on d. In the new generic the decisions on d
are unchanged. Both the sampled input and the selected row may be new. -/
def RealizeTest (B R b d H δ f w T W : M.Domain) (Γ : M.Domain → Prop) : Prop :=
  ∃ Λ, Generic_d M B R B Λ ∧ Λ b ∧ (∀ p, M.mem p d → (Λ p ↔ Γ p)) ∧
    ∃ u : M.Domain → (extension_l M zf B R B Λ).Domain, (∀ x t, Check_d M b x t → Qval_d M B R B Λ t (u x)) ∧
    (∀ x y, (extension_l M zf B R B Λ).mem y (u x) ↔ ∃ i, M.mem i x ∧ u i = y) ∧ Function.Injective u ∧
    ∃ F, Qval_d M B R B Λ f F ∧ ∃ i, M.mem i δ ∧
      ∃ y x, Entry_d (extension_l M zf B R B Λ) y x F ∧
        (∀ a, M.mem a T → Flag M W Γ a → ¬InTree_d (extension_l M zf B R B Λ) (u w) (u a) y) ∧
        (extension_l M zf B R B Λ).MemberSubset x (u w) ∧
        ∀ n, M.mem n w → ((extension_l M zf B R B Λ).mem (u n) x ↔ ∃ p, Λ p ∧ RowBit_d M H i n p)

/-- The table W is arbitrary and the stage d is allowed to be much later
than e. Only the successful lift changes the combined filter. -/
def Replay (J₀ : kpair_convention_l.Interpretation M) (B R D S b e H δ f w T j : M.Domain) : Prop :=
  ∀ d, M.mem d D → ent d e S →
    ∀ Γ, Generic_d M d R B Γ → ∀ W, Flags J₀ w T j W Γ →
      RealizeTest Z B R b d H δ f w T W Γ

def SamplerName (B R b e f w : M.Domain) (ord : Cond_order_d M B R B) : Prop :=
  Name_d M B f ∧
  ∀ Λ, ∀ gen : Generic_d M B R B Λ, Λ b → (∃ p, M.mem p e ∧ Λ p) →
    ∀ u : M.Domain → (extension_l M zf B R B Λ).Domain, (∀ x t, Check_d M b x t → Qval_d M B R B Λ t (u x)) →
    ∀ F, Qval_d M B R B Λ f F →
      (∃ P, (extension_l M zf B R B Λ).IsPowerSetOf P (u w) ∧
        (extension_l M zf B R B Λ).IsSetFunctionFromTo (pairing (preserves_zfc_l ord Z gen)) F P P) ∧ Uniform_d (extension_l M zf B R B Λ) (u w) F ∧ Separates_d (extension_l M zf B R B Λ) (u w) F


include py prep gen gb chk full inj gs in
theoremₛ replay_test (bk : Book_d M w P T)
    (he : M.mem e D) (hit : ∃ p, M.mem p e ∧ Ω p)
    (replay : Replay Z pairs B R D S b e H δ f w T j)
    {F' U' : (target).Domain} (vf : Qval_d M B R B Ω f F')
    (code : TestCode_d (pairing ez) (ι w) (ι T) (ι j) U') :
    Strikes_d (target) (ι w) (ι H) G' (ι δ) F' U' := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨t,nt,vu⟩ := value_name_l (M := M) (B := B) (R := R) (z := B) (U := Ω) U'
  have miss : MissedCode_d (pairing ez) U' F' G' (ι H) (ι δ) (ι T) (ι j) (ι w) := ⟨code,no⟩
  obtain_dep ⟨p,gp,keep⟩ := missed_test Z prep.sys.order gen gb ι chk gs vu vf miss
  have small := CantorMass.trans Z (countable_book Z prep.omega py bk) prep.inf.2
  obtain_dep ⟨d,q,W,hd,de,qd,gq,qp,rows⟩ := capture_test Z prep gen he hit gp small b t
  have g := prep.sys.local_generic Z hd gen ⟨q,qd,gq⟩
  have flags := (flags_iff Z prep.omega py ez ι inj full bk
    (rows Ω gen gb ⟨q,qd,gq⟩ ι chk _ vu) code.1).mp code
  obtain_dep ⟨Λ,γ,lb,same,u,check,all,one,F,fF,i,hi,y,x,yx,out,sub,bits⟩ := replay d hd de _ g W flags
  have lq := (same _ qd).mpr ⟨qd,gq⟩
  have lp := γ.upward q p lq (gen.proper p gp).1 qp
  obtain_dep ⟨G,gs',_⟩ := Generic_d.value_set_l zf prep.sys.order γ u
    (fun x => (gval_check_map_l prep.sys.order zf γ lb u check x (u x)).mpr rfl)
  obtain_dep ⟨U,tU⟩ := name_value_l (R := R) (z := B) (U := Λ) nt
  obtain_dep ⟨valid,bad⟩ := keep Λ γ lp u check G gs' U F tU fF
  have store := rows Λ γ lb ⟨q,qd,lq⟩ u check U tU
  apply bad
  refine ⟨u i,(all _ _).mpr ⟨i,hi,rfl⟩,y,x,yx,?_,
    (checked_point Z (preserves_zfc_l prep.sys.order Z γ) u one all gs').mpr ⟨sub,bits⟩⟩
  intro yes
  obtain_dep ⟨l,hl,⟨r,⟨rd,lr⟩,lrow⟩,tree⟩ := (entered_iff u all store valid.1).mp yes
  exact out l hl ⟨r,(same _ rd).mp lr,lrow⟩ tree

include py prep gen gb chk full inj gs in
theoremₛ replay_sampler (bk : Book_d M w P T)
    (he : M.mem e D) (hit : ∃ p, M.mem p e ∧ Ω p) (dc : M.mem δ c)
    (chart : SamplerName Z B R b e f w prep.sys.order)
    (replay : Replay Z pairs B R D S b e H δ f w T j) :
    FoundSampler_d (pairing ez) G' (ι H) (ι c) (ι T) (ι j) (ι w) := by
  obtain_dep ⟨F,vf⟩ := name_value_l (R := R) (z := B) (U := Ω) chart.1
  obtain_dep ⟨power,uni,sep⟩ := chart.2 Ω gen gb hit ι chk F vf
  exact ⟨ι δ,(full c _).mpr ⟨δ,dc,rfl⟩,F,power,uni,sep,
    fun _ h => replay_test Z py prep gen gb ι chk full inj gs bk he hit replay vf h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
