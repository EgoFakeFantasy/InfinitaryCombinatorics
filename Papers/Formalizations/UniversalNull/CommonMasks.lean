import Formalizations.UniversalNull.CoreComposition
import Formalizations.UniversalNull.CoreSquare
import Formalizations.UniversalNull.OldMasks
import Formalizations.UniversalNull.ClopenTests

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
open Forest Insertion RandomInput Samples Samples.Pricing Samples.Average Birth
open YesMetaZFC.SetTheory.InnerModel
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {Λ Δ : M.Domain} (rand : Full_d pairs w P N O)
    (reg : Forest.Regular_d M N O I J z)
    (book : ClosedBook_d M w P Λ) (code : MaskBook_d pairs w P N I Δ)
    {N₁ : Structure.{u}} (Z₁ : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (ei : Function.Injective e) (ef : ∀ x y, N₁.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (j : N₁.Domain → N₂.Domain)
    (ji : Function.Injective j) (jf : ∀ a y, N₂.mem y (j a) ↔ ∃ x, N₁.mem x a ∧ j x = y)
    (ι : M.Domain → N₂.Domain) (inj : Function.Injective ι)
    (all : ∀ x y, N₂.mem y (ι x) ↔ ∃ a, M.mem a x ∧ ι a = y)
    (comm : ∀ x, j (e x) = ι x)
variable {A' T' P' K' L' ρ' : N₁.Domain} {A₂' T₂' P₂' K₂' H₂' ρ₂' G' z₂' : N₂.Domain}
    (nat : N₁.IsOmega (e w)) (old : Full_d (ip Z₁) (e w) P' A' T')
    (nat₂ : N₂.IsOmega (ι w)) (new : Full_d (ip Z₂) (ι w) P₂' A₂' T₂')
    (ro : Forest.Regular_d N₂ A₂' T₂' K₂' H₂' z₂')
    (alg : BooleanZF.Cba_d (ip Z₂) K₂' H₂' z₂')
    (mid : ClosedBook_d N₁ (e w) P' L')
    (fρ : N₁.IsSetFunctionFromTo (ip Z₁) ρ' (e I) K')
    (read : InterpretsMasks_d (ip Z₁) (e w) P' A' (e I) (e Λ) (e Δ) ρ')
    (read₂ : InterpretsMasks_d (ip Z₂) (ι w) P₂' A₂' (ι I) (ι Λ) (ι Δ) ρ₂')
    (fnG : N₂.IsSetFunctionFromTo (ip Z₂) G' (j K') K₂')
    (link : ∀ a, N₁.mem a K' → ∀ y, Entry_d N₂ (j a) y G' ↔
      CoreImage Z₁ Z₂ j (e w) P' A' L' P₂' A₂' a y)

include Z code Z₁ ei ef read in
theoremₛ mask_image {a' : N₁.Domain} (ai : M.mem a I) (ax : Entry_d N₁ (e a) a' ρ') :
    CoreImage Z Z₁ e w P N Λ P' A' a a' := by
  obtain_dep ⟨X,Y,dx,cy,rep⟩ := (read _ ((image_member_l e ei ef).mpr ai) _).mp ax
  obtain_dep ⟨b,U,bu,eq,rfl⟩ := image_entry_pull_l kp Z₁.1 e ei ef dx
  obtain rfl := ei eq
  obtain ⟨_,mu,ua⟩ := (code _ _).mp bu
  exact ⟨U,Y,mu,ua,cy,rep⟩

include Z hw py rand reg book code Z₁ ei ef Z₂ ji jf inj all comm nat old nat₂ new ro alg
    mid fρ read read₂ fnG link in
theoremₛ common_masks :
    ∃ Q, TestAlgebra_d (ip Z₂) K₂' H₂' z₂' Q ∧ ∀ d, N₂.mem d Q →
      ∃ a W, M.mem a I ∧ N₁.mem W K' ∧ Entry_d N₁ (e a) W ρ' ∧
        Entry_d N₂ (ι a) d ρ₂' ∧ Entry_d N₂ (j W) d G' := by
  obtain_dep ⟨Q,test,cuts⟩ := clopen_tests Z₂ nat₂ new ro alg
  have cover := covers_after Z hw py rand reg book code Z₂ ι inj all
  refine ⟨Q,test,?_⟩
  intro d hd
  obtain ⟨_,X,cx,rep⟩ := (cuts d).mp hd
  obtain_dep ⟨b,bi,Y,by',cy⟩ := cover P₂' new.2.1.1 X cx
  have bd := (read₂ _ bi _).mpr ⟨Y,X,by',cy,rep⟩
  obtain_dep ⟨a,ai,rfl⟩ := (all _ _).mp bi
  obtain_dep ⟨W,wk,aw⟩ := fρ.2.2 _ ((image_member_l e ei ef).mpr ai)
  obtain_dep ⟨v,_,wv⟩ := fnG.2.2 _ ((image_member_l j ji jf).mpr wk)
  have first := mask_image Z code Z₁ e ei ef read ai aw
  have second := (link _ wk _).mp wv
  have other := mask_image Z code Z₂ ι inj all read₂ ai bd
  have ew := comm w
  have joint := core_composition Z hw py Z₁ e ei ef Z₂ j ji jf nat old.2.1.1
    (ew.symm ▸ nat₂) (ew.symm ▸ new.2.1.1) rand old (ew.symm ▸ new) book mid first second
  have same : (fun x => j (e x)) = ι := funext comm
  rw [same] at joint
  have eq := core_image_unique Z hw py book rand Z₂ ι inj all nat₂ new joint other
  exact ⟨a,W,ai,wk,aw,bd,eq ▸ wv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
