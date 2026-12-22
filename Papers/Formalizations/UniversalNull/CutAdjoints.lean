import Formalizations.UniversalNull.PositiveCarrier

/-! Successive projections through intermediate subalgebras agree with the direct projection, including on elements already below the cut. -/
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
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (lo : PositiveCarrier_d pairs Q T z D V b) (hi : PositiveCarrier_d pairs A T z C S c)
    (big : PositiveCarrier_d pairs H T z U R u)
    (pr : CutAdjoint_d pairs C S D V f) (pg : CutAdjoint_d pairs U R C S g)
    (ph : CutAdjoint_d pairs U R D V h)

include Z lo in
theoremₛ carrier_unique (other : PositiveCarrier_d pairs Q T z D' V' b') (base : Cba_d pairs Q T z) :
    D = D' ∧ V = V' ∧ b = b' := by
  obtain rfl := Z.1.eq_of_same_members D D' fun x => (lo.1.1 _).trans (other.1.1 _).symm
  obtain rfl := lo.2.1.eq_of_pairMember_iff Z.1 other.2.1 fun x y =>
    (lo.1.2 _ _).trans (other.1.2 _ _).symm
  have hb := lo.2.2.1
  have hb' := other.2.2.1
  exact ⟨rfl,rfl,base.order.antisymm _ _ ((lo.1.1 _).mp hb).1 ((lo.1.1 _).mp hb').1
    ((lo.1.2 _ _).mp (other.2.2.2 _ hb)).2.2 ((lo.1.2 _ _).mp (lo.2.2.2 _ hb')).2.2⟩

include Z pr in
theoremₛ cut_below (px : ent p x f) (hy : M.mem y D) : ent p y S ↔ ent x y V := by
  obtain_dep ⟨I,sec,id⟩ := pr.2
  exact sec.2.2 _ _ _ _ px ((id _ _).mpr ⟨hy,rfl⟩)

include lo in
theoremₛ cut_equal (base : Cba_d pairs Q T z) (hx : M.mem x D) (hy : M.mem y D)
    (same : ∀ d, M.mem d D → (ent x d V ↔ ent y d V)) : x = y := by
  have ord := part_order Z base (fun _ h => h) lo.1
  exact base.order.antisymm _ _ ((lo.1.1 _).mp hx).1 ((lo.1.1 _).mp hy).1
    ((lo.1.2 _ _).mp ((same _ hy).mpr (ord.refl _ hy))).2.2
    ((lo.1.2 _ _).mp ((same _ hx).mp (ord.refl _ hx))).2.2

include lo pr in
theoremₛ cut_adjoint_unique (base : Cba_d pairs Q T z) (other : CutAdjoint_d pairs C S D V g) :
    f = g := by
  have law p x y (px : ent p x f) (py : ent p y g) : x = y :=
    cut_equal Z lo base (pr.1.1.output_mem_of_pairMember px)
      (other.1.1.output_mem_of_pairMember py)
      (fun _ hd => (cut_below Z pr px hd).symm.trans (cut_below Z other py hd))
  apply pr.1.1.1.1.eq_of_pairMember_iff Z.1 other.1.1.1.1
  intro p x
  constructor
  · intro px
    obtain_dep ⟨y,_,py⟩ := other.1.1.2.2 _ (pr.1.1.input_mem_of_pairMember px)
    exact (law _ _ _ px py).symm ▸ py
  intro px
  obtain_dep ⟨y,_,py⟩ := pr.1.1.2.2 _ (other.1.1.input_mem_of_pairMember px)
  exact law _ _ _ py px ▸ py

include lo pr pg ph in
theoremₛ cut_adjoint_compose (base : Cba_d pairs Q T z) : Composite_d M g f h := by
  have same p x y t (px : ent p x h) (py : ent p y g) (yt : ent y t f) : x = t := by
    refine cut_equal Z lo base (ph.1.1.output_mem_of_pairMember px)
      (pr.1.1.output_mem_of_pairMember yt) ?_
    intro d hd
    obtain_dep ⟨I,sec,id⟩ := pr.2
    have dc := sec.1.output_mem_of_pairMember ((id _ _).mpr ⟨hd,rfl⟩)
    exact (cut_below Z ph px hd).symm.trans
      ((cut_below Z pg py dc).trans (cut_below Z pr yt hd))
  intro p x
  constructor
  · intro px
    obtain_dep ⟨y,hy,py⟩ := pg.1.1.2.2 _ (ph.1.1.input_mem_of_pairMember px)
    obtain_dep ⟨t,_,yt⟩ := pr.1.1.2.2 _ hy
    exact ⟨y,py,(same _ _ _ _ px py yt).symm ▸ yt⟩
  rintro ⟨y,py,yx⟩
  obtain_dep ⟨t,_,pt⟩ := ph.1.1.2.2 _ (pg.1.1.input_mem_of_pairMember py)
  exact same _ _ _ _ pt py yx ▸ pt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
