import Formalizations.UniversalNull.ChartArrival
import Formalizations.UniversalNull.EarlierStage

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
open Forest RandomInput
variable {Γ Ω Λ Γ₀ Γ₁ : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
variable (hu : M.mem u D) (above : ∀ x y, ent x y J ↔ M.mem x u ∧ M.mem y u ∧ ent x y R)
    (gu : Generic_d M u J u Λ) (agrees : ∀ x, M.mem x u → (Ω x ↔ Λ x))
local_alias "Ult" => extension_l M zf B R B Ω
local_alias "New" => extension_l M zf u J u Λ
local_alias "Start" => extension_l M zf e V e Γ₀
local_alias "zl" => preserves_zfc_l (prep.sys.restricted_order Z hu above) Z gu
local_alias "zu" => preserves_zfc_l prep.sys.order Z gen
variable (he : M.mem e D) (rel : ∀ p q, ent p q V ↔ M.mem p e ∧ M.mem q e ∧ ent p q R)
    (g₀ : Generic_d M e V e Γ₀) (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)

include prep hu above gu he rel g₀ hb top in
theoremₛ inserted_point (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (chart : LocalChart Z e V w t (prep.sys.restricted_order Z he rel))
    (nf : Name_d M B f) (cont : Continues Z B R b e w t f prep.sys.order)
    (hd : M.mem d D) (ud : ent u d S) (ue : ent u e S)
    (old : ∀ p, M.mem p d → (Earlier M R Λ p ↔ Γ p))
    (root : ∀ p, M.mem p e → (Earlier M R Λ p ↔ Γ₀ p))
    (hi : M.mem i δ) (hs : M.mem s D) (us : ent u s S)
    (read : ReadsIndex_d M w B R H s i)
    (down : ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
    (gp : Γ₀ p) (k : M.Domain → (Start).Domain)
    (checkK : ∀ x a, Check_d M p x a → Qval_d M e V e Γ₀ a (k x))
    (ground : ∀ x y, (Start).mem y (k x) ↔ ∃ r, M.mem r x ∧ k r = y)
    {L : (Start).Domain} (vl : Qval_d M e V e Γ₀ t L)
    (gq : Λ q) (j : M.Domain → (New).Domain)
    (checkJ : ∀ x a, Check_d M q x a → Qval_d M u J u Λ a (j x))
    (σ : (Start).Domain → (New).Domain) (inj : Function.Injective σ)
    (all : ∀ x y, (New).mem y (σ x) ↔ ∃ r, (Start).mem r x ∧ σ r = y)
    (same : ∀ x, σ (k x) = j x)
    {x' y' Q : (New).Domain} (power : (New).IsPowerSetOf Q (j w))
    (hx : (New).mem x' Q) (hy : (New).mem y' Q)
    (pt : GraphClosure_d (New) (j w) (σ L) y' x')
    (out : ∀ a, M.mem a T → Flag M W Γ a → ¬InTree_d (New) (j w) (j a) y')
    (row : ∀ n, M.mem n w → ((New).mem (j n) x' ↔
      ∃ p, M.mem p s ∧ Earlier M R Λ p ∧ RowBit_d M H i n p)) :
    RealizeTest Z B R b d H δ f w T W Γ := by
  obtain_dep ⟨Ω,gen,agrees⟩ := prep.sys.extend_fibre Z hu above gu enum onto
  have law := fun {d} (hd : M.mem d D) (ud : ent u d S) p (hp : M.mem p d) =>
    obtained_earlier Z prep gen hu gu agrees hd ud hp
  have qu := (gu.proper _ gq).1
  have gb := gen.upward q b ((agrees _ qu).mpr gq) hb (top q (prep.sys.inside _ hu _ qu).1)
  obtain_dep ⟨ι,chk,full,one⟩ := check_map_l prep.sys.order zf gen gb
  obtain_dep ⟨m,injM,allM,fix,_⟩ := prep.sys.compare_fibre Z hu above gu gen agrees gq gb j checkJ ι chk
  obtain_dep ⟨F,vf⟩ := name_value_l (R := R) (z := B) (U := Ω) nf
  refine ⟨Ω,gen,gb,fun p hp => (law hd ud p hp).trans (old p hp),ι,chk,full,one,F,vf,i,hi,
    m y',m x',?_,?_,?_,?_⟩
  · have same' := fun x hp => (law he ue x hp).trans (root x hp)
    rw [←same w] at pt power
    exact chart_arrives Z prep.sys he rel g₀ gen same' gb ι chk chart cont gp k checkK ground vl
      zl σ inj all m injM allM (fun a => (congrArg m (same a)).trans (fix a)) power hy hx pt vf
  · intro a ha active tree
    rw [←fix w,←fix a] at tree
    exact out a ha active ((image_tree m injM allM).mp tree)
  · rw [←fix w]
    exact (subset_iff m injM allM).mpr ((power x').mp hx)
  intro n hn
  rw [←fix n]
  exact (image_member_l m injM allM).trans ((row n hn).trans
    (obtained_row Z prep gen hu gu agrees hs us read hn (down n hn)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
