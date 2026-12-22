import Formalizations.UniversalNull.AmbientInclusion

/-! Pass to a genuine graph representative of an order before coding it in H(k). Boolean and probability predicates only inspect ordered pairs. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
open Forest Samples
variable (law : ∀ x y, ent x y T ↔ ent x y R)

include law in
theoremₛ same_meet (A x y a : M.Domain) : Meet_d pairs A T x y a ↔ Meet_d pairs A R x y a := by
  have row : ∀ x y, M.PairMember pairs x y T ↔ M.PairMember pairs x y R := law
  simp only [Meet_d,row]

include law in
theoremₛ same_imp (A x y a : M.Domain) : Imp_d pairs A T x y a ↔ Imp_d pairs A R x y a := by
  have row : ∀ x y, M.PairMember pairs x y T ↔ M.PairMember pairs x y R := law
  simp only [Imp_d,row,same_meet Z law]

include law in
theoremₛ same_sup (A X a : M.Domain) : Bsup_d pairs A T X a ↔ Bsup_d pairs A R X a := by
  have row : ∀ x y, M.PairMember pairs x y T ↔ M.PairMember pairs x y R := law
  simp only [Bsup_d,row]

include law in
theoremₛ regraph_algebra (alg : Cba_d pairs A T z) : Cba_d pairs A R z := by
  have ord : Order_d pairs A R :=
    ⟨fun x hx => (law _ _).mp (alg.order.refl _ hx),
      fun _ _ _ hx hy hd xy yd => (law _ _).mp
        (alg.order.trans _ _ _ hx hy hd ((law _ _).mpr xy) ((law _ _).mpr yd)),
      fun _ _ hx hy xy yx => alg.order.antisymm _ _ hx hy ((law _ _).mpr xy) ((law _ _).mpr yx)⟩
  refine ⟨⟨ord,alg.bot_mem,fun x hx => (law _ _).mp (alg.bot_le _ hx),?_,?_,?_⟩,?_⟩
  · exact fun x y hx hy => (alg.meet x y hx hy).imp fun m => (same_meet Z law A x y m).mp
  · exact fun x y hx hy => (alg.imp x y hx hy).imp fun m => (same_imp Z law A x y m).mp
  · exact fun x y m hx n d => alg.double_neg _ _ _ hx ((same_imp Z law _ _ _ _).mpr n)
      ((same_imp Z law _ _ _ _).mpr d)
  exact fun X sub => (alg.sup X sub).imp fun m => (same_sup Z law A X m).mp

include law in
theoremₛ regraph_embedding (hom : Cbh_d pairs K L o A T z F) : Cbh_d pairs K L o A R z F := by
  refine ⟨⟨hom.function,hom.zero,?_,?_⟩,?_⟩
  · exact fun _ _ _ _ _ _ a b c m =>
      (same_meet Z law _ _ _ _).mp (hom.meet _ _ _ _ _ _ a b c m)
  · exact fun _ _ _ _ a b n => (same_imp Z law _ _ _ _).mp (hom.neg _ _ _ _ a b n)
  intro E x y sub sup xy
  obtain ⟨up,least⟩ := hom.sup E x y sub sup xy
  exact ⟨fun _ _ he ab => (law _ _).mp (up _ _ he ab),
    fun _ hu bd => (law _ _).mp (least _ hu (fun x y hx h => (law _ _).mpr (bd x y hx h)))⟩

include law in
theoremₛ regraph_old (old : Old_d pairs A T z Q) : Old_d pairs A R z Q := by
  simpa only [Old_d,same_sup Z law,same_meet Z law,same_imp Z law] using old

include law in
theoremₛ regraph_price (price : Probability_d pairs w A T z σ) : Probability_d pairs w A R z σ := by
  have row : ∀ x y, M.PairMember pairs x y T ↔ M.PairMember pairs x y R := law
  simpa only [Probability_d,same_meet Z law,BooleanZF.Join_d,row,law] using price

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
