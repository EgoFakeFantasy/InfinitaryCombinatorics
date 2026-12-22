import Formalizations.UniversalNull.LocalProbes

/-! Refinement at a finer internal mesh absorbs a fixed error. Deciding one price and then the other suffices for relative complements. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}

include Z hw in
theoremₛ refine_local (c : Mesh Z hw)
    (work : ∀ n : Mesh Z hw, ∀ p, M.mem p D → ∃ q, M.mem q D ∧ ent q p R ∧
      ∀ a, M.mem a D → ent a q R → ∀ σ f g, ∀ test : ProbePair_d pairs w B S z T Q a σ f g,
      ∀ r s, ∀ xr : ent x r f, ∀ xs : ent x s g,
        Near (digit (test.2.2.1.2.1 _ _ xr) n) (digit (test.2.2.2.1.2.1 _ _ xs) n) c) :
    LocalEquality_d pairs w B S z T Q D R x := by
  intro m hm p hp
  let k : Mesh Z hw := ⟨m,hm⟩
  obtain_dep ⟨q,hq,qp,hit⟩ := work ((c+1)*k+1) p hp
  refine ⟨q,hq,qp,?_⟩
  intro a ha aq σ f g test r s xr xs
  have hr := test.2.2.1.2.1 _ _ xr
  have hs := test.2.2.2.1.2.1 _ _ xs
  have bound := hit a ha aq _ _ _ test r s xr xs
  exact (digit_close_iff Z hw hr hs k).mpr
    ⟨refine_digit Z hw hr hs k c bound.1,refine_digit Z hw hs hr k c bound.2⟩

theoremₛ drop_common_cost {i j k l m n : Mesh Z hw}
    (big : Near (i+k) (j+l) m) (small : Near i j n) : Near k l (m+n) := by
  constructor
  · apply le_of_add_le_add_left (a := i)
    calc
      _ ≤ j+l+m := big.1
      _ ≤ i+n+l+m := add_le_add_left (add_le_add_left small.2 _) _
      _ = _ := by ac_rfl
  apply le_of_add_le_add_left (a := j)
  calc
    _ ≤ i+k+m := big.2
    _ ≤ j+n+k+m := add_le_add_left (add_le_add_left small.1 _) _
    _ = _ := by ac_rfl

include alg hw ord in
theoremₛ local_difference (hx : M.mem x B) (hy : M.mem y B) (yx : ent y x S)
    (neg : Imp_d pairs B S y z u) (m : Meet_d pairs B S x u d)
    (sX : LocalEquality_d pairs w B S z T Q D R x)
    (sY : LocalEquality_d pairs w B S z T Q D R y) :
    LocalEquality_d pairs w B S z T Q D R d := by
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d hx hy neg
    (meet_comm_d pairs (meet_of_le_l pairs alg.order hy hx yx)) m
  apply refine_local Z hw (1+1+1+(1+1)+1)
  intro n p hp
  obtain_dep ⟨q,hq,qp,eqx⟩ := sX _ n.mem _ hp
  obtain_dep ⟨b,hb,bq,eqy⟩ := sY _ n.mem _ hq
  refine ⟨b,hb,ord.trans _ _ _ hb hq hp bq qp,?_⟩
  intro a ha ab σ f g test r s dr ds
  have pf := test.2.2.1
  have pg := test.2.2.2.1
  obtain_dep ⟨l,xl⟩ := pf.1 _ hx
  obtain_dep ⟨j,xj⟩ := pg.1 _ hx
  obtain_dep ⟨i,yi⟩ := pf.1 _ hy
  obtain_dep ⟨k,yk⟩ := pg.1 _ hy
  have same := (digit_close_iff Z hw (pf.2.1 _ _ xl) (pg.2.1 _ _ xj) n).mp
    (eqx _ ha (ord.trans _ _ _ ha hb hq ab bq) _ _ _ test _ _ xl xj)
  have diff := (digit_close_iff Z hw (pf.2.1 _ _ yi) (pg.2.1 _ _ yk) n).mp
    (eqy _ ha ab _ _ _ test _ _ yi yk)
  have lhs := sum_error (pf.2.1 _ _ yi) (pf.2.1 _ _ dr) (pf.2.1 _ _ xl)
    (pf.2.2.1 _ _ _ _ _ _ yi dr xl dis join) n
  have rhs := sum_error (pg.2.1 _ _ yk) (pg.2.1 _ _ ds) (pg.2.1 _ _ xj)
    (pg.2.2.1 _ _ _ _ _ _ yk ds xj dis join) n
  exact drop_common_cost Z hw ((lhs.trans same).trans rhs.symm) diff

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
