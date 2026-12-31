import Formalizations.UniversalNull.RandomTrace
import Formalizations.UniversalNull.CompletionPull
import Formalizations.UniversalNull.MissingCover
import Formalizations.UniversalNull.ClosedCores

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

variable (rand : RandomInput.Full_d pairs w P D V)

include hw rand in
theoremₛ random_principal (pr : Rpr_d D V D X a) :
    RandomInput.Represents_d pairs w P D X a := by
  have hx := (pr.1.1 _ pr.2.1).1
  have mx := ((rand.1 _).mp hx).1
  obtain_dep ⟨b,op,xb⟩ := event_of_meas Z hw rand mx
  obtain_dep ⟨Y,_,ya⟩ := open_represents Z hw rand pr.1
  have ba := (represents_order Z hw rand mx xb ya).mpr (((ya _).mp pr.2.1).2)
  have ab := pr.2.2 b op ((xb _).mpr ⟨hx,almost_incl Z hw P fun _ h => h⟩)
  exact Z.1.eq_of_same_members b a (fun v => ⟨ba v,ab v⟩) ▸ xb

include hw rand in
theoremₛ almost_common (hx : M.mem X D) (hy : M.mem Y D) (le : Almost_d pairs w P X Y) :
    Cmp_d M D V D X Y := by
  have od := rand.2.2.1
  obtain_dep ⟨B,R,z,fam,empty,ord,_⟩ := ropen_completion_l zf od
  have ro : Regular_d M D V B R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨f,ff,_,_,law⟩ := completion_principal Z od rand.2.1.2.1 rand.2.2.2.2 ro
  obtain_dep ⟨a,_,ya⟩ := ff.2.2 _ hy
  have pr := law _ _ ya
  exact pr.dense_l zf od ((random_principal Z hw rand pr X).mpr ⟨hx,le⟩)
    X (below_refl_l od hx (Insertion.proper Z hx))

theoremₛ clopen_closed (cl : Clopen_d M w P X) : CantorMass.Closed_d M w P X := by
  obtain_dep ⟨sub,n,hn,dec⟩ := cl
  exact ⟨sub,fun x hx nx => ⟨n,hn,fun y _ xy hy => nx (dec _ hy _ hx (fun _ h => (xy _ h).symm))⟩⟩

theoremₛ closed_expansion (xk : M.mem X K) (ex : RandomInput.Expand_d M w P X Y) :
    Cores_d M w P K X Y := by
  intro x
  refine (ex _).trans (and_congr_right fun _ => ⟨fun h => ⟨X,xk,fun _ p => p,h⟩,?_⟩)
  rintro ⟨T,_,sub,h⟩ i hi
  obtain_dep ⟨y,hy,eq⟩ := h i hi
  exact ⟨y,sub _ hy,eq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
