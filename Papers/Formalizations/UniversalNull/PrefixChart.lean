import Formalizations.UniversalNull.TableMovement
import Formalizations.UniversalNull.PrefixOpen

/-! A prefix attachment followed by a nonsingular homeomorphism is a bijection onto the corresponding clopen. This chart applies to both table coordinates and remaining inputs. -/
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
open Forest Insertion RandomInput Prefix Support
variable {Ω : M.Domain}
variable (small : fin Ω) (cart : prod X w P) (fam : Family_d pairs w P X F)
    (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)
variable (hn : M.mem n w) (cap : Tube_d M P n a U)
    (adm : Admissible_d pairs w P h l) (range : Pre_d M P h A U) (sub : M.MemberSubset A P)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate PrefixChart_d / prefixChart_m (w P n a U h l A g) in M using Λ :=
  ⟪n ∈ w ∧ CantorMass.tube_sat_l(P,n,a,U) ∧ RandomInput.admissible_sat_l(w,P,h,l) ∧
    pre_sat_l(P,h,A,U) ∧ CantorMass.clopen_sat_l(w,P,A) ∧
    Formula.satisfies_isBijectionFromTo_iff(g,P,A) ∧
    ∀ x y, entry_sat_l(x,y,g) ↔ x ∈ P ∧ ∃ u ∈ P, Prefix.attach_sat_l(w,n,a,x,u) ∧ entry_sat_l(u,y,h)⟫

include hw py hn cap adm range sub in
theoremₛ prefix_chart :
    ∃ g, PrefixChart_d pairs w P n a U h l A g := by
  have fh := adm.1.1
  have fl := adm.1.2.1
  have rev := adm.1.2.2.1
  have cl := pre_clopen Z fl adm.1.2.2.2.2 (clopen_tube hn cap) (twin_pre Z adm.1 sub range)
  obtainₛ g,fg,read := ⟪x ∈ P ↦ y ∈ A | ∃ u ∈ P, Prefix.attach_sat_l(w,n,a,x,u) ∧
    entry_sat_l(u,y,h)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨u,hu,xu⟩ := Prefix.attach Z hw py hn a x
    obtain_dep ⟨y,_,uy⟩ := fh.2.2 u hu
    exact ⟨y,u,hu,xu,uy⟩
  case unique =>
    rintro x _ y z ⟨u,hu,xu,uy⟩ ⟨v,hv,xv,vz⟩
    obtain rfl := Prefix.unique Z hw py hn hu hv xu xv
    exact fh.1.2 _ _ _ uy vz
  case bound =>
    rintro x y _ ⟨u,hu,xu,uy⟩
    exact (read_pre Z fh range uy).mp ((cap _).mpr ⟨hu,xu.1⟩)
  refine ⟨g,hn,cap,adm,range,cl,⟨⟨fg,?_⟩,?_⟩,read⟩
  · intro x t y xy ty
    obtain_dep ⟨hx,u,_,xu,uy⟩ := (read _ _).mp xy
    obtain_dep ⟨ht,v,_,tv,vy⟩ := (read _ _).mp ty
    obtain rfl := fl.1.2 _ _ _ ((rev _ _).mp uy) ((rev _ _).mp vy)
    exact Prefix.injective Z hw py hx ht xu tv
  intro y hy
  obtain_dep ⟨u,hu,yu⟩ := fl.2.2 y (sub _ hy)
  have uy := (rev _ _).mpr yu
  obtain_dep ⟨x,hx,xu⟩ := Prefix.strip Z hw py (((cap _).mp ((read_pre Z fh range uy).mpr hy)).2)
  exact ⟨x,hx,(read _ _).mpr ⟨hx,u,hu,xu,uy⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
