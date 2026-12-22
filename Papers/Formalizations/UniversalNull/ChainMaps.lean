import Formalizations.UniversalNull.ThreadProjection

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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable (baseLine : OrderChain_d pairs θ B G)
    (threads : ThreadUnion_d pairs θ E A X) (baseSet : ThreadUnion_d pairs θ B G Y)
    (ord : ThreadOrder_d M θ E X R) (lowOrd : ThreadOrder_d M θ B Y S)
local_alias "lowEnds" => baseLine.2.2.2.1
local_alias "lowBond" => baseLine.2.2.2.2.1

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate ChainMaps_d / chainMaps_m (θ E A B G F) in M using I₀ :=
  ⟪singleRow_sat_l(F) ∧ (∀ i ∈ θ, ∃ f, entry_sat_l(i,f,F)) ∧
    (∀ i ∈ θ, ∀ D V U T f, orderAt_sat_l(E,i,D,V) → orderAt_sat_l(B,i,U,T) →
      entry_sat_l(i,f,F) → Formula.satisfies_isFunctionFromTo_iff(f,D,U)) ∧
    ∀ j ∈ θ, ∀ i ∈ j, ∀ f g p q r s, entry_sat_l(i,f,F) → entry_sat_l(j,g,F) →
      entry_sat_l(p,q,f) → entry_sat_l(r,s,g) → passage_sat_l(A,i,j,p,r) → passage_sat_l(G,i,j,q,s)⟫

set_predicate ThreadImage_d / threadImage_m (θ A G F x y) in M using I₀ :=
  ⟪∃ i ∈ θ, ∃ f p q, entry_sat_l(i,f,F) ∧ entry_sat_l(p,q,f) ∧
    stageThread_sat_l(θ,A,i,p,x) ∧ stageThread_sat_l(θ,G,i,q,y)⟫

set_predicate ThreadMap_d / threadMap_m (θ A G F X Y h) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,X,Y) ∧
    ∀ i ∈ θ, ∀ f p q x y, entry_sat_l(i,f,F) → entry_sat_l(p,q,f) → entry_sat_l(x,y,h) →
      stageThread_sat_l(θ,A,i,p,x) → stageThread_sat_l(θ,G,i,q,y)⟫
end

include line in
theoremₛ move_thread (hi : M.mem i θ) (hj : M.mem j θ) (ij : Active_d M i j)
    (tx : StageThread_d pairs θ A i p x) (jr : ent j r x) : StageThread_d pairs θ A j r x := by
  rcases ij with rfl | ij
  · obtain_dep ⟨_,_,e,_⟩ := endpoints _ hi
    obtain rfl := (pass_eq Z line e e ((tx.2 _ _).mp jr).2).2.2
    exact tx
  obtain_dep ⟨f,L,a⟩ := bond _ hj _ ij
  exact thread_raise Z line hj ij a ((pass_link Z line hj ij a).1.mp ((tx.2 _ _).mp jr).2) tx

include line baseLine threads baseSet in
theoremₛ align_threads (hx : M.mem x X) (hy : M.mem y Y) :
    ∃ i, M.mem i θ ∧ ∃ p q, PointAt_d M E i p ∧ PointAt_d M B i q ∧
      StageThread_d pairs θ A i p x ∧ StageThread_d pairs θ G i q y := by
  obtain_dep ⟨k,hk,r,_,t⟩ := (threads _).mp hx
  obtain_dep ⟨i,hi,ki,q,hq,ty⟩ := later_thread Z baseLine baseSet hk hy
  obtain_dep ⟨p,ip⟩ := thread_value Z t hi
  obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
  exact ⟨i,hi,p,q,⟨D,V,e,coordinate_mem Z line threads hx e ip⟩,hq,move_thread Z line hk hi ki t ip,ty⟩

variable (maps : ChainMaps_d pairs θ E A B G F)
include baseLine maps

theoremₛ thread_image_raise (hi : M.mem i θ) (hj : M.mem j θ) (ij : M.mem i j)
    (fi : ent i f F) (gj : ent j g F) (pq : ent p q f) (rs : ent r s g)
    (tx : StageThread_d pairs θ A i p x) (ty : StageThread_d pairs θ G i q y)
    (xt : StageThread_d pairs θ A j r x) : StageThread_d pairs θ G j s y := by
  have pr := ((tx.2 _ _).mp (thread_base Z hj xt)).2
  have qs := maps.2.2.2 _ hj _ ij _ _ _ _ _ _ fi gj pq rs pr
  exact move_thread Z baseLine hi hj (.inr ij) ty ((ty.2 _ _).mpr ⟨hj,qs⟩)

include line in
theoremₛ thread_image_unique (a : ThreadImage_d pairs θ A G F x y)
    (b' : ThreadImage_d pairs θ A G F x z) : y = z := by
  obtain_dep ⟨i,hi,f,p,q,fi,pq,tx,ty⟩ := a
  obtain_dep ⟨j,hj,g,r,s,gj,rs,xt,zt⟩ := b'
  rcases line.1.compare_eq_l Z.1 hi hj with rfl | ij | ji
  · obtain rfl := maps.1 _ _ _ fi gj
    obtain_dep ⟨_,_,e,_⟩ := endpoints _ hi
    obtain_dep ⟨_,_,u,_⟩ := lowEnds _ hi
    obtain rfl := (pass_eq Z line e e ((tx.2 _ _).mp (thread_base Z hi xt)).2).2.2
    obtain rfl := (maps.2.2.1 _ hi _ _ _ _ _ e u fi).1.2 _ _ _ pq rs
    exact thread_unique Z ty zt
  · exact thread_unique Z (thread_image_raise Z baseLine maps hi hj ij fi gj pq rs tx ty xt) zt
  exact thread_unique Z ty (thread_image_raise Z baseLine maps hj hi ji gj fi rs pq xt zt tx)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
