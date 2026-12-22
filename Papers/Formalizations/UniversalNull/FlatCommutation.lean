import Formalizations.UniversalNull.FlatRates
import Formalizations.UniversalNull.FlatSection

/-! Both projection and section commute on the nose in the flat product square. All old probability names are carried by those same columns. -/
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

include pr base comp in
theoremₛ column_keys (sec : Section_d pairs A S U T q m)
    (small : LeftColumn_d M B g m I) (large : LeftColumn_d M H r m N)
    (hi : ent h i p) (hx : ent h x N) (it : ent i t I) :
    ∃ a, KPair_d M x h a ∧ KPair_d M t i a := by
  obtain_dep ⟨_,u,a,hu,ua,xa⟩ := (large _ _).mp hx
  obtain_dep ⟨_,v,b,iv,vb,tb⟩ := (small _ _).mp it
  obtain_dep ⟨j,hj,ju⟩ := (comp _ _).mp hu
  obtain rfl := pr.1.1.2 _ _ _ hi hj
  obtain rfl := base.1.1.2 _ _ _ ju iv
  obtain rfl := sec.1.1.2 _ _ _ ua vb
  exact ⟨_,xa,tb⟩

include oh ob oa pr base other comp mid flat hw in
theoremₛ common_product (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b B) (top : ∀ i, M.mem i B → ent i b J)
    (proj : Projection_d pairs H R U T r)
    (s : Section_d pairs H R B J p P) (sec : Section_d pairs A S U T q m) :
    ∃ I N c n F,
      LeftColumn_d M B g m I ∧ fn I B L ∧
      (∀ l, (∀ t i, ent t i l ↔ M.mem t L ∧ ∃ a, KPair_d M t i a) → Section_d pairs L W B J l I) ∧
      LeftColumn_d M H r m N ∧ fn N H D ∧
      (∀ k, (∀ x h, ent x h k ↔ M.mem x D ∧ ∃ a, KPair_d M x h a) → Section_d pairs D V H R k N) ∧
      ent b c I ∧ M.mem c L ∧ (∀ i, M.mem i L → ent i c W) ∧
      Projection_d pairs D V L W n ∧ Section_d pairs D V L W n F ∧
      OnFirst_d M D p n ∧ OnFirst_d M L P F ∧
      (∀ h i x t, ent h i p → ent h x N → ent i t I → ent x t n) ∧
      (∀ i h t x, ent i h P → ent i t I → ent h x N → ent t x F) ∧
      StateSquare_d M w B J b H R p L W c D V n I N ∧
      (Fa_d pairs w B J b H R p → Fa_d pairs w L W c D V n) := by
  obtain_dep ⟨I,small,fi,left⟩ := grid_section Z base sec mid
  obtain_dep ⟨N,large,fnN,right⟩ := grid_section Z proj sec flat
  obtain_dep ⟨c,hc,bc⟩ := fi.2.2 _ hb
  obtain_dep ⟨l,pl,fst⟩ := Insertion.first Z base other mid
  have high := section_high Z pl (left _ fst) top bc
  obtain_dep ⟨n,pn,drop,sq⟩ := flat_rates Z hw oh ob oa pr base other comp mid flat enum onto
    hb top small fi left large fnN bc
  obtain_dep ⟨F,sF,push⟩ := flat_section Z comp mid flat pn s drop
  refine ⟨I,N,c,n,F,small,fi,left,large,fnN,right,bc,hc,high,pn,sF,drop,push,?_,?_,sq,?_⟩
  · intro h i x t hi hx it
    obtain ⟨a,xa,ta⟩ := column_keys Z pr base comp sec small large hi hx it
    exact (drop _ _).mpr ⟨fnN.output_mem_of_pairMember hx,h,a,i,xa,hi,ta⟩
  · intro i h t x ih it hx
    obtain ⟨a,xa,ta⟩ := column_keys Z pr base comp sec small large (s.2.1 _ _ ih) hx it
    exact (push _ _).mpr ⟨fi.output_mem_of_pairMember it,i,a,h,ta,ih,xa⟩
  intro paid
  exact fa_of_square Z ob oh pr hb top enum onto (Insertion.order Z mid ob oa)
    (Insertion.order Z flat oh oa) pn hc high paid sq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
