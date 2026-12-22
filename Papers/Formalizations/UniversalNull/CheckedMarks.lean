import Formalizations.UniversalNull.OldOpen
import Formalizations.UniversalNull.ReadActual
import Formalizations.UniversalNull.CheckedPayoff

/-! Reading a checked truth table uses its old marks, even when the base completion has new elements. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth

include Z Z' inj full in
theoremₛ checked_mark {W : N₁.Domain} :
    Mark_d N₁ (ι T) (ι x) (ι n) (ι k) W ↔ ∃ Y, Mark_d M T x n k Y ∧ ι Y = W := by
  constructor
  · rintro ⟨a,key,ay⟩
    obtain ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full ay
    obtain ⟨u,d,nd,ud⟩ := Pricing.label_exists Z x n k
    have eq := inj (Pricing.label_unique Z' key
      (show Pricing.Label_d N₁ (ι u) (ι x) (ι n) (ι k) from
        ⟨ι d,image_kpair_l ι full nd,image_kpair_l ι full ud⟩))
    exact ⟨q,⟨p,eq.symm ▸ (show Pricing.Label_d M u x n k from ⟨d,nd,ud⟩),pq⟩,rfl⟩
  rintro ⟨Y,⟨a,⟨d,nd,ad⟩,ay⟩,rfl⟩
  exact ⟨ι a,⟨ι d,image_kpair_l ι full nd,image_kpair_l ι full ad⟩,(edge _ _ _).mp ay⟩

include Z Z' inj full in
theoremₛ checked_table {K' H' z' : N₁.Domain} (base : Forest.Regular_d M B R K H z)
    (base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' z') (tab : Pricing.Table_d M w A K T) :
    Pricing.Table_d N₁ (ι w) (ι A) K' (ι T) := by
  intro x hx n hn k hk
  obtain ⟨x₀,hx₀,rfl⟩ := (full _ _).mp hx
  obtain ⟨n₀,hn₀,rfl⟩ := (full _ _).mp hn
  obtain ⟨k₀,hk₀,rfl⟩ := (full _ _).mp hk
  obtain ⟨Y,hy,m,one⟩ := tab _ hx₀ _ hn₀ _ hk₀
  have hy' := (base'.1 _).mpr (transfer_open Z Z' ι inj full ((base.1 _).mp hy))
  refine ⟨ι Y,hy',(checked_mark Z Z' ι inj full).mpr ⟨Y,m,rfl⟩,?_⟩
  intro W other
  obtain ⟨U,mu,rfl⟩ := (checked_mark Z Z' ι inj full).mp other
  exact congrArg ι (one _ mu)

variable (ord : Cond_order_d M B R B)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
variable (e : M.Domain → (Ext).Domain) (ee : Function.Injective e)
    (ef : ∀ a y, (Ext).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ce : ∀ a v, Check_d M b a v → Qval_d M B R B Ω v (e a))

include ord gen ee ef ce in
theoremₛ graph_reads_at (gb : Ω b) {u' : (Ext).Domain}
    (graph : Birth.Graph_d zf B R b u Y X) (vu : Qval_d M B R B Ω u u') :
    ReadsAt ez e w D X Ω u' := by
  apply graph_reads ez e ee ef
  obtain_dep ⟨_,_,_,cells⟩ := graph
  intro x U xu
  obtain_dep ⟨_,C,one,hit⟩ := cells x U xu
  apply (hit.value_l zf ord gen gb vu e ef ce).trans
  exact ⟨fun ⟨a,ha,h⟩ => (one a).mp ha ▸ h,fun h => ⟨x,(one x).mpr rfl,h⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
