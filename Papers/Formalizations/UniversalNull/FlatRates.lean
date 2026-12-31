import Formalizations.UniversalNull.FlatColumns
import Formalizations.UniversalNull.GridRates
import Formalizations.UniversalNull.ShrinkSquare

/-! Transfer a state along products over a base below the old lower algebra. Rebracketing lets the existing grid and restriction theorems act on the specified flat columns. -/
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

include hw oh ob oa pr base other comp mid flat in
theoremₛ flat_rates (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b B) (top : ∀ i, M.mem i B → ent i b J)
    (small : LeftColumn_d M B g m I) (fi : fn I B L)
    (left : ∀ l, (∀ t i, ent t i l ↔ M.mem t L ∧ ∃ a, KPair_d M t i a) →
      Section_d pairs L W B J l I)
    (large : LeftColumn_d M H r m N) (fnN : fn N H D) (bc : ent b c I) :
    ∃ n, Projection_d pairs D V L W n ∧ OnFirst_d M D p n ∧
      StateSquare_d M w B J b H R p L W c D V n I N := by
  obtain_dep ⟨l,pl,fst⟩ := Insertion.first Z base other mid
  have sec := left _ fst
  obtain_dep ⟨E,K,nested⟩ := make_grid Z H R L W p l
  obtain_dep ⟨d,pd,snd⟩ := Insertion.second Z pr pl nested
  obtain_dep ⟨f,iso⟩ := rebracket Z pr comp fst mid flat nested
  obtain_dep ⟨n,pn,path⟩ := Insertion.compose Z (iso_projection Z iso) pd
  obtain_dep ⟨j,pj,adj,rev⟩ := grid_retract Z pd iso path
  obtain_dep ⟨O,inner,fnO,_⟩ := grid_section Z pr sec nested
  have along := flat_columns Z pr comp iso small large inner fnN fnO
  have ol := Insertion.order Z mid ob oa
  have od := Insertion.order Z flat oh oa
  have hc := fi.output_mem_of_pairMember bc
  have high := section_high Z pl sec top bc
  have before := grid_rates Z hw ob oh pr hb top ol pl sec hc high nested pd snd enum onto inner fnO
  exact ⟨n,pn,grid_rebracket Z pr snd iso path,
    shrink_square Z ol od pn hc high pj rev adj enum onto fnN along before⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
