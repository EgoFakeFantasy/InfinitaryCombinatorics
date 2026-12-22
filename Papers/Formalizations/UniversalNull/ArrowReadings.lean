import Formalizations.UniversalNull.BooleanArrows
import Formalizations.UniversalNull.StageSplice
import Formalizations.UniversalNull.LowerReadings
import Formalizations.UniversalNull.TwinColumns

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
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (named : NamedPoints_d M D N) (he : M.mem e D) (hd : M.mem d D)
    (src : BooleanZF.Cba_d pairs X T z) (dst : BooleanZF.Boolean_d pairs Y L o)
    (left : TaggedTop_d pairs d V X T z Φ) (right : TaggedTop_d pairs e V Y L o Ψ)
    (hom : BooleanZF.Cbh_d pairs X T z Y L o F)
    (mono : ∀ x y t, ent x t F → ent y t F → x = y)
variable (apart : ∀ d e, M.mem d D → M.mem e D → ∀ p, M.mem p d → M.mem p e → d = e)
    (self : ∀ d, M.mem d D → ent d d S)
    (law : ∀ p q, ent p q R ↔ PointsBelow_d M D S V N p q)
    (ed : ent e d S) (keep : PreservesNames_d M N Φ Ψ F)

include named he right apart self law in
theoremₛ owner_tagged : TaggedTop_d pairs e R Y L o Ψ := by
  refine ⟨right.1,right.2.1,right.2.2.1,?_⟩
  intro p q x y px qy
  exact (at_owner apart self named law he (right.1.1.input_mem_of_pairMember px)
    (right.1.1.input_mem_of_pairMember qy)).trans (right.2.2.2 _ _ _ _ px qy)

include named he hd right apart law ed in
theoremₛ arrow_reading (hp : M.mem p d) (qy : ent q y Ψ)
    (qp : Retains_d M N q p) (lx : ent l x Ψ) : ent l p R ↔ ent x y L :=
  (retained_order apart named law he hd ed hp (right.1.1.input_mem_of_pairMember qy)
    qp (right.1.1.input_mem_of_pairMember lx)).trans (right.2.2.2 _ _ _ _ lx qy)

include named he hd left right hom mono apart law ed keep in
theoremₛ shows_arrow : ShowsBelow_d M R L Ψ Φ F := by
  intro p x y px xy l z lz
  obtain_dep ⟨q,t,_,qp,xt,qt⟩ := retained_value Z left right hom mono keep px
  obtain rfl := hom.function.1.2 _ _ _ xy xt
  exact arrow_reading Z named he hd right apart law ed (left.1.1.input_mem_of_pairMember px) qt qp lz

include named he hd apart law ed self in
theoremₛ copied_below (picks : ∀ p, M.mem p d → ∃ q, M.mem q A ∧ M.mem q e ∧ Retains_d M N q p) :
    LowerCopy_d M e R d A := by
  intro p hp
  obtain_dep ⟨q,hq,qe,qp⟩ := picks _ hp
  exact ⟨q,hq,fun l hl => (retained_order apart named law he hd ed hp qe qp hl).trans
    (at_owner apart self named law he hl qe).symm⟩

include named he hd apart law ed self in
theoremₛ copied_coordinate (hp : M.mem p d) (hq : M.mem q e)
    (qp : Retains_d M N q p) (qy : ent q y Ψ) (fe : fn Ψ e Y)
    (read : ∀ x r, ent x r P → (M.mem x y ↔ ent r z R)) :
    CoordinateValue_d M R Ψ P z p :=
  ⟨q,y,qy,fun _ _ lx => (retained_order apart named law he hd ed hp hq qp
    (fe.input_mem_of_pairMember lx)).trans
    (at_owner apart self named law he (fe.input_mem_of_pairMember lx) hq).symm,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
