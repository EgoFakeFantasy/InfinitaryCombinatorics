import Formalizations.UniversalNull.GridRebracket
import Formalizations.UniversalNull.GridSection

/-! The two columns for an old endpoint agree under the actual rebracketing map. -/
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
variable (oh : Cond_order_d M H R H) (ob : Cond_order_d M B J B) (oa : Cond_order_d M A S A)
    (pr : Projection_d pairs H R B J p) (base : Projection_d pairs B J U T g)
    (other : Projection_d pairs A S U T q)
    (comp : Composite_d M p g r) (mid : Grid_d M B J A S g q L W)
    (flat : Grid_d M H R A S r q D V)
    (pl : Projection_d pairs L W B J l)
    (fst : ∀ t b, ent t b l ↔ M.mem t L ∧ ∃ a, KPair_d M t b a)
    (nested : Grid_d M H R L W p l E K)
    (pd : Projection_d pairs E K L W d)
    (snd : ∀ y t, ent y t d ↔ M.mem y E ∧ ∃ h, KPair_d M y h t)
    (iso : Iso_d pairs p D V E K f)
    (pn : Projection_d pairs D V L W n)
    (path : Composite_d M f d n)

theoremₛ compose_on_points (first : fn f H D) (second : fn g D E) (direct : fn h H E)
    (send : ∀ x y z, ent x y f → ent y z g → ent x z h) : Composite_d M f g h := by
  intro x z
  refine ⟨?_,fun ⟨y,xy,yz⟩ => send _ _ _ xy yz⟩
  intro xz
  obtain_dep ⟨y,hy,xy⟩ := first.2.2 x (direct.input_mem_of_pairMember xz)
  obtain_dep ⟨u,_,yu⟩ := second.2.2 y hy
  exact ⟨y,xy,direct.1.2 _ _ _ (send x y u xy yu) xz ▸ yu⟩

theoremₛ section_high (pr : Projection_d pairs H R B J p) (sec : Section_d pairs H R B J p I)
    (top : ∀ i, M.mem i B → ent i b J) (bx : ent b x I) :
    ∀ y, M.mem y H → ent y x R := by
  intro y hy
  obtain_dep ⟨i,hi,yi⟩ := pr.1.2.2 _ hy
  exact (sec.2.2 _ _ _ _ yi bx).mpr (top _ hi)

include pr comp iso in
theoremₛ flat_columns (small : LeftColumn_d M B g m I) (large : LeftColumn_d M H r m N)
    (inner : LeftColumn_d M H p I O) (fnN : fn N H D) (fnO : fn O H E) :
    Composite_d M N f O := by
  apply compose_on_points Z fnN iso.1.1.1 fnO
  intro h x y hx xy
  obtain_dep ⟨hh,u,a,hu,ua,xa⟩ := (large _ _).mp hx
  obtain_dep ⟨b,hb,bu⟩ := (comp _ _).mp hu
  obtain_dep ⟨i,v,j,t,xi,ij,tj,yi⟩ := iso.2.1 _ _ xy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xa xi
  obtain rfl := pr.1.1.2 _ _ _ hb ij
  have bt := (small _ _).mpr ⟨pr.1.output_mem_of_pairMember hb,_,_,bu,ua,tj⟩
  exact (inner _ _).mpr ⟨hh,_,_,hb,bt,yi⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
