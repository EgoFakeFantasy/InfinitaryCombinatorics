import Formalizations.UniversalNull.ThreadAdjunction
import Formalizations.UniversalNull.StateContinuity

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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate ThreadLeg_d / threadLeg_m (θ E A X i L) in M using I₀ :=
  ⟪(∃ D V, orderAt_sat_l(E,i,D,V) ∧ Formula.satisfies_isFunctionFromTo_iff(L,D,X)) ∧
    ∀ p x, entry_sat_l(p,x,L) ↔ pointAt_sat_l(E,i,p) ∧ stageThread_sat_l(θ,A,i,p,x)⟫

set_predicate ThreadLimit_d / threadLimit_m (θ E A X R) in M using I₀ :=
  ⟪threadUnion_sat_l(θ,E,A,X) ∧ threadOrder_sat_l(θ,E,X,R) ∧ cond_order_sat_l(X,R,X)⟫
end

theoremₛ same_leg (a : ThreadLeg_d pairs θ E A X i L) (b' : ThreadLeg_d pairs θ E A X i I) :
    L = I := by
  obtain_dep ⟨⟨_,_,_,fl⟩,ra⟩ := a
  obtain_dep ⟨⟨_,_,_,fi⟩,rb⟩ := b'
  exact fl.1.1.eq_of_pairMember_iff Z.1 fi.1.1 fun p x => (ra _ _).trans (rb _ _).symm

include line

theoremₛ thread_limit : ∃ X R, ThreadLimit_d pairs θ E A X R := by
  obtain_dep ⟨X,hx⟩ := thread_union Z line
  obtain_dep ⟨R,ord,oc⟩ := thread_order Z line hx
  exact ⟨X,R,hx,ord,oc⟩

theoremₛ thread_leg (lim : ThreadLimit_d pairs θ E A X R) (hi : M.mem i θ) :
    ∃ L, ThreadLeg_d pairs θ E A X i L := by
  obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
  obtain_dep ⟨_,L,_,sec,_,read⟩ := thread_projection Z line lim.1 lim.2.1 hi e
  exact ⟨L,⟨D,V,e,sec.1⟩,fun p x => (read _ _).trans (and_congr (point_at Z line e _).symm Iff.rfl)⟩

theoremₛ leg_section (lim : ThreadLimit_d pairs θ E A X R) (hi : M.mem i θ)
    (e : OrderAt_d M E i D V) (a : ThreadLeg_d pairs θ E A X i L) :
    ∃ f, Projection_d pairs X R D V f ∧ Section_d pairs X R D V f L := by
  obtain_dep ⟨f,I,pr,sec,_,read⟩ := thread_projection Z line lim.1 lim.2.1 hi e
  have b' : ThreadLeg_d pairs θ E A X i I :=
    ⟨⟨D,V,e,sec.1⟩,fun p x => (read _ _).trans (and_congr (point_at Z line e _).symm Iff.rfl)⟩
  obtain rfl := same_leg Z a b'
  exact ⟨f,pr,sec⟩

theoremₛ leg_composite (hj : M.mem j θ) (ij : M.mem i j) (a : PriceLink_d M A i j f L)
    (b' : ThreadLeg_d pairs θ E A X j I) (d : ThreadLeg_d pairs θ E A X i J) :
    Composite_d M L I J := by
  have hi := line.1.transitive _ hj _ ij
  obtain_dep ⟨D,V,e,fj⟩ := d.1
  obtain_dep ⟨U,T,u,fi⟩ := b'.1
  have sec := (chain_link Z line hj ij e u a).2
  apply compose_on_points Z sec.1 fi fj
  intro p q x pq qx
  obtain_dep ⟨y,_,py⟩ := fj.2.2 _ (sec.1.input_mem_of_pairMember pq)
  have ty := thread_raise Z line hj ij a pq ((d.2 _ _).mp py).2
  obtain rfl := thread_unique Z ((b'.2 _ _).mp qx).2 ty
  exact py

theoremₛ leg_covers (lim : ThreadLimit_d pairs θ E A X R) (hx : M.mem x X) :
    ∃ i, M.mem i θ ∧ ∃ L p, ThreadLeg_d pairs θ E A X i L ∧ ent p x L := by
  obtain_dep ⟨i,hi,p,hp,tx⟩ := (lim.1 _).mp hx
  obtain_dep ⟨L,leg⟩ := thread_leg Z line lim hi
  exact ⟨i,hi,L,p,leg,(leg.2 _ _).mpr ⟨hp,tx⟩⟩

theoremₛ leg_top (lim : ThreadLimit_d pairs θ E A X R) (hi : M.mem i θ) (e : OrderAt_d M E i D V)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V) :
    ∃ c, M.mem c X ∧ ∀ x, M.mem x X → ent x c R := by
  obtain_dep ⟨L,a⟩ := thread_leg Z line lim hi
  obtain_dep ⟨f,pr,sec⟩ := leg_section Z line lim hi e a
  obtain_dep ⟨c,hc,bc⟩ := sec.1.2.2 _ hb
  exact ⟨c,hc,section_high Z pr sec top bc⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
