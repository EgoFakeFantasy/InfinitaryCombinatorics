import Formalizations.UniversalNull.FubiniPoint
import Formalizations.UniversalNull.PositiveBase

/-! A point escaping the horizontal exceptional set leaves a positive closed vertical condition in the intermediate extension. -/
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
open Forest Insertion Samples
open RandomInput Prefix
variable (random : Full_d pairs w P D V)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (ι : M.Domain → M'.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, M'.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
    (nat : M'.IsOmega (ι w)) {P' x' r' : M'.Domain} (py' : M'.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "traceAt" => fun K => InTree_d M' (ι w) (ι K) x'
variable {O' X' Y' C' I' V' U' y' z' : M'.Domain}
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "vert" => VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O'

theoremₛ complement_of_open (op : CantorMass.Open_d M w P U)
    (cut : ∀ x, M.mem x K ↔ M.mem x P ∧ ¬ M.mem x U) : Closed_d M w P K := by
  refine ⟨fun _ h => ((cut _).mp h).1,?_⟩
  intro x hx out
  have xu := Classical.byContradiction fun h => out ((cut x).mpr ⟨hx,h⟩)
  obtain_dep ⟨n,hn,inside⟩ := op.2 x xu
  exact ⟨n,hn,fun y hy xy yk => ((cut y).mp yk).2 (inside y hy xy)⟩

include inj all in
theoremₛ misses_open (cut : ∀ x, M.mem x K ↔ M.mem x P ∧ ¬ M.mem x U)
    (trace : InTree_d M' (ι w) (ι K) x') :
    ¬ ∃ n, M'.mem n (ι w) ∧ Inside_d M' (ι P) (ι U) n x' := by
  rintro ⟨n,hn,inside⟩
  obtain_dep ⟨a,ha,xa⟩ := trace n hn
  obtain_dep ⟨b,hb,rfl⟩ := (all K a).mp ha
  obtain ⟨bp,out⟩ := (cut b).mp hb
  exact out ((mem).mp (inside _ ((mem).mpr bp) xa))

include inj all in
theoremₛ follows_by_miss (cut : ∀ x, M.mem x U ↔ M.mem x P ∧ ¬ M.mem x K)
    (avoid : ¬ ∃ n, M'.mem n (ι w) ∧ Inside_d M' (ι P) (ι U) n x') :
    InTree_d M' (ι w) (ι K) x' := by
  intro n hn
  apply Classical.byContradiction
  intro none
  apply avoid
  refine ⟨n,hn,?_⟩
  intro a ha xa
  obtain_dep ⟨b,hb,rfl⟩ := (all P a).mp ha
  exact (mem).mpr ((cut b).mpr ⟨hb,fun e => none ⟨ι b,(mem).mpr e,xa⟩⟩)

include hw py Z' inj all nat py' in
theoremₛ positive_vertical (pt : M'.mem x' P') (vo : vert)
    (hr : M.mem r w) (book : ∀ X, M.mem X H ↔ NearlyFull_d pairs w P r X)
    (base : RectBase_d M w P f g U H B)
    (avoid : ¬ ∃ n, M'.mem n (ι w) ∧ Inside_d M' (ι P) (ι B) n x')
    (cut : ∀ y, M'.mem y V' ↔ M'.mem y P' ∧ ¬ M'.mem y O') :
    ¬ Null_d tar (ι w) P' V' := by
  intro null
  obtain_dep ⟨C,⟨cc,E,comp,tiny⟩,co⟩ := conull_clopen Z' nat py' (vertical_open vo) cut null
    ((mem).mpr hr)
  obtain_dep ⟨A,X,rect,⟨n,hn,inside⟩,tr⟩ := clopen_section Z hw py Z' ι inj all nat py' pt vo cc co
  obtainₛ Y,diff := ⟪y ∈ P | y ∉ X⟫
  have old := ((checked_law Z Z' ι inj all hw py).2 P' py').1.1
  have sub : M.MemberSubset Y P := fun _ h => ((diff _).mp h).1
  have trace y (hy : M.mem y P) : M'.mem (ι y) E ↔ M.mem y Y := by
    rw [comp,diff,tr y hy]
    exact ⟨fun e => ⟨hy,e.2⟩,fun e => ⟨old _ ((mem).mpr hy),e.2⟩⟩
  have small := (check_tiny Z Z' ι inj all hw nat py sub trace hr).mp tiny
  have xh := (book X).mpr ⟨rect.2.1,Y,diff,small⟩
  apply avoid
  refine ⟨n,hn,?_⟩
  intro a ha eq
  obtain_dep ⟨b,hb,rfl⟩ := (all P a).mp ha
  exact (mem).mpr ((base b).mpr ⟨hb,A,X,(mem).mp (inside _ ha eq),xh,rect⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
