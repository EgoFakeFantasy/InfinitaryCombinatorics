import Formalizations.UniversalNull.LimitSections
import Formalizations.UniversalNull.RestrictionMap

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (sec : Section_d pairs U T D V g L) (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
variable (ph : Projection_d pairs X R U T h)
    (pa : Projection_d pairs X R C S a) (up : Section_d pairs X R C S a I)
    (square : ∀ p x i j, ent p x I → ent p i f → ent x j h → ent i j L)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
local_alias "slice" => projected M D V g Ξ
local_alias "atU" => extension_l M zf U T U Ξ
local_alias "zu" => preserves_zfc_l ou Z gg
variable (e : M.Domain → (atU).Domain)
    (chk : ∀ x s, Check_d M c x s → Qval_d M U T U Ξ s (e x))
    (inj : Function.Injective e)
    (full : ∀ x v, (atU).mem v (e x) ↔ ∃ p, M.mem p x ∧ e p = v)
    {Q' R' : (atU).Domain}
    (dst : ∀ y, (atU).mem y Q' ↔ ∃ x, M.mem x X ∧ Accepted M h Ξ x ∧ e x = y)
    (oq : ∀ x y, (atU).mem (e x) Q' → (atU).mem (e y) Q' →
      (Entry_d (atU) (e x) (e y) R' ↔ ent x y R))
local_alias "ut" => interp zu
local_alias "edgeU" => Entry_d (atU)

include od oc pr ou sec ph pa up square gg inj full dst oq in
theoremₛ limit_restriction {P' S' : (atU).Domain}
    (src : ∀ y, (atU).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f slice p ∧ e p = y)
    (op : ∀ p q, (atU).mem (e p) P' → (atU).mem (e q) P' →
      (edgeU (e p) (e q) S' ↔ ent p q S)) :
    ∃ F, (atU).IsSetFunctionFromTo ut F P' Q' ∧
      (∀ p q x y, edgeU p x F → edgeU q y F → edgeU p q S' → edgeU x y R') ∧
      (∀ p q x y, edgeU p x F → edgeU q y F → Cmp_d (atU) Q' R' Q' x y →
        Cmp_d (atU) P' S' P' p q) ∧
      ∀ p x, edgeU p x F ↔ (atU).mem p P' ∧ edgeU p x (e I) := by
  refine restriction_pattern Z zu e inj full up.1 ?_ ?_ op oq ?_ ?_ ?_
  · intro p hp
    obtain_dep ⟨r,hr,_,rfl⟩ := (src _).mp hp
    exact ⟨r,hr,rfl⟩
  · intro x hx
    obtain_dep ⟨y,hy,_,rfl⟩ := (dst _).mp hx
    exact ⟨y,hy,rfl⟩
  · intro p x hp px
    obtain_dep ⟨q,_,aq,eq⟩ := (src _).mp hp
    obtain rfl := inj eq
    exact (dst _).mpr ⟨x,up.1.output_mem_of_pairMember px,
      (limit_live Z od pr sec ph up square gg px).mp aq,rfl⟩
  · exact fun p q x y px qy => (up.2.2 _ _ _ _ (up.2.1 _ _ px) qy).mpr
  intro p q x y z px qy hz zx zy
  obtain_dep ⟨u,hu,au,eq⟩ := (dst _).mp hz
  obtain rfl := inj eq
  obtain_dep ⟨r,hr,ar,rp,rq⟩ := limit_meet Z od oc pr sec ph pa up square gg px qy hu au zx zy
  exact ⟨r,(src _).mpr ⟨r,hr,ar,rfl⟩,rp,rq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
