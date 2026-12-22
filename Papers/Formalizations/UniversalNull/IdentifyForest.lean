import Formalizations.UniversalNull.RelativeForest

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
variable {N₀ : Structure.{u}} (zn : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ p, M.mem p x ∧ ι p = y)
    {Γ : M.Domain → Prop} {Y' Q' V' D' J' t' : N₀.Domain}
    (gs : ∀ y, N₀.mem y Y' ↔ ∃ p, Γ p ∧ ι p = y)
    (live : ∀ y, N₀.mem y Q' ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y)
    (le : ∀ p q, N₀.mem (ι p) Q' → N₀.mem (ι q) Q' → (Entry_d N₀ (ι p) (ι q) V' ↔ ent p q R))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) zn.1

theoremₛ restrict_labels (sys : System_d pairs w P X Q R b D J)
    (le : ∀ p q, M.mem p Q → M.mem q Q → (ent p q R ↔ ent p q V)) :
    System_d pairs w P X Q V b D J := by
  refine ⟨sys.1,sys.2.1,?_⟩
  intro p q
  rw [sys.2.2 p q]
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro hq
  have iff k x a c (pa : Label_d M p k x a) (qc : Label_d M q k x c) :=
    le a c (label_mem Z ((sys.2.1 p).mp hp).1 pa) (label_mem Z ((sys.2.1 q).mp hq).1 qc)
  exact ⟨fun f k hk x hx a c pa qc => (iff _ _ _ _ pa qc).mp (f k hk x hx a c pa qc),
    fun f k hk x hx a c pa qc => (iff _ _ _ _ pa qc).mpr (f k hk x hx a c pa qc)⟩

include Z zn inj all gs live le in
theoremₛ identify_forest
    (rf : RelativeForest_d (pairing zn) t' D' J' (ι w) (ι s) (ι G) (ι R) (ι b) Y') :
    ∃ P' X', N₀.IsPowerSetOf P' (ι w) ∧ N₀.mem (ι b) Q' ∧
      System_d (pairing zn) (ι w) P' X' Q' V' (ι b) D' J' := by
  obtain_dep ⟨P',X',Q,V,pp,sel,rel,hb,_,sys,_⟩ := rf
  have sel' := relative_live Z zn ι inj all gs sel
  have eq := zn.1.eq_of_same_members Q Q' (fun x => (sel' _).trans (live _).symm)
  subst Q
  refine ⟨P',X',pp,hb,restrict_labels zn sys ?_⟩
  intro p q hp hq
  obtain_dep ⟨x,_,_,rfl⟩ := (live _).mp hp
  obtain_dep ⟨y,_,_,rfl⟩ := (live _).mp hq
  exact (rel _ _).trans ((and_iff_right hp).trans ((and_iff_right hq).trans
    ((edge _ _ _).symm.trans (le _ _ hp hq).symm)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
