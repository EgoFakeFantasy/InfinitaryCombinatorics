import Formalizations.UniversalNull.RectangleOld

/-! Density of the original product suffices. There is no density hypothesis on its full random extension. -/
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

variable {Δ Θ Φ Ψ Γ : M.Domain}
    (ob : Cond_order_d M B R B) (oc : Cond_order_d M C S C)
    (first : ProjectSection_d pairs B R C S f Δ) (second : ProjectSection_d pairs B R D V g Θ)
    (op : Cond_order_d M P W P)
    (alg : BooleanZF.Cba_d pairs A T o) (pos : PositivePart_d M A T o D V)
    (left : Projection_d pairs N O P W h)
    (leftCol : ProjectSection_d pairs D V N O α Φ) (rightCol : ProjectSection_d pairs D V Q U β Ψ)
    (tiles : Tiles_d M P W O U h k α β)
    (restr : ∀ x y, ent x y Φ ↔ M.mem x N ∧ ent x y H)
    (dense : DenseTiles_d pairs A T D h k H Ψ)
    (across : ∀ i a r, ent i a Φ → ent a r Θ → ∃ d, ent d r Δ)
    (comp : Composite_d M Ψ Θ Γ)

include ob oc first second op alg pos left leftCol rightCol tiles restr dense across comp in
theoremₛ dense_input (rect : HasRectangle_d M B R Δ Θ p) : HasRectangle_d M B R Δ Γ p := by
  refine product_rectangle Z ob oc (part_order Z alg (fun _ h => h) pos) first second ?_ rect
  intro s hs
  obtain_dep ⟨i,j,u,a,b,m,iu,ju,ia,jb,meet,le⟩ := dense _ hs
  have hi := left.1.input_mem_of_pairMember iu
  have hu := left.1.output_mem_of_pairMember iu
  have ia' := (restr _ _).mpr ⟨hi,ia⟩
  have zero := tile_nonzero Z leftCol.1 leftCol.2 rightCol.2 alg pos tiles iu ju hu
    (op.refl _ hu) (op.refl _ hu) ia' jb meet
  have hm := (pos.1 _).mpr ⟨meet.1,zero⟩
  have ha := leftCol.2.1.output_mem_of_pairMember ia'
  have hb := rightCol.2.1.output_mem_of_pairMember jb
  obtain_dep ⟨r,_,ar⟩ := second.2.1.2.2 _ ha
  obtain_dep ⟨y,_,by'⟩ := second.2.1.2.2 _ hb
  obtain_dep ⟨d,dr⟩ := across _ _ _ ia' ar
  obtain ⟨ma,mb⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  refine ⟨a,b,m,d,j,r,y,hm,(pos.2 _ _).mpr ⟨hm,ha,ma⟩,(pos.2 _ _).mpr ⟨hm,hb,mb⟩,
    ar,by',dr,(comp _ _).mpr ⟨b,jb,by'⟩,?_⟩
  intro t ht ta tb
  have ht' := ((pos.1 _).mp ht).1
  have tm := (meet.2 _ ht').mpr ⟨((pos.2 _ _).mp ta).2.2,((pos.2 _ _).mp tb).2.2⟩
  exact (pos.2 _ _).mpr ⟨ht,hs,alg.order.trans _ _ _ ht' meet.1 ((pos.1 _).mp hs).1 tm le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
