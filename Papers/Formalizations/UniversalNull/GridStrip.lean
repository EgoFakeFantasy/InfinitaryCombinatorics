import Formalizations.UniversalNull.MeanOrder
import Formalizations.UniversalNull.ProfileInsert

/-! A double digit sum counts the triples below the graph, for arbitrary internally finite sets of rows and voters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Profiles_d / profiles_m (w I J G) in M using K₀ :=
  ⟪∀ i ∈ I, ∃ f, entry_sat_l(i,f,G) ∧ profile_sat_l(w,J,f) ∧
    ∀ g, entry_sat_l(i,g,G) → Formula.satisfies_extensionalEq_iff_eq(g,f)⟫
set_predicate GridStrip_d / gridStrip_m (E D G n Y) in M using K₀ :=
  ⟪∀ u, u ∈ Y ↔ ∃ i ∈ E, ∃ f X, entry_sat_l(i,f,G) ∧ strip_sat_l(D,f,n,X) ∧
    ∃ x ∈ X, kpair_sat_l(u,i,x)⟫
set_predicate GridTotal_d / gridTotal_m (E D G n k) in M using K₀ :=
  ⟪∃ Y, GridStrip_d(E,D,G,n,Y) ∧ Formula.satisfies_isCardinalOf_iff(k,Y)⟫
end

variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)

def rowOf (a : M.mem i I) (p : Profiles_d pairs w I J G) := (p i a).choose

theorem row_entry (a : M.mem i I) : ent i (rowOf Z a p) G := (p i a).choose_spec.1
theorem row_profile (a : M.mem i I) : Profile_d pairs w J (rowOf Z a p) :=
  (p i a).choose_spec.2.1

include p ei dj fe fd in
theoremₛ grid_strip_exists :
    ∃ Y, GridStrip_d (M := M) E D G n.val Y ∧ fin Y := by
  let N := n.val
  obtainₛ A,ad := ⟪D × N⟫ using pairs
  obtainₛ B,be := ⟪E × A⟫ using pairs
  obtainₛ Y,cut := ⟪u ∈ B | ∃ i ∈ E, ∃ f X, entry_sat_l(i,f,G) ∧ strip_sat_l(D,f,N,X) ∧
    ∃ x ∈ X, kpair_sat_l(u,i,x)⟫ using pairs
  have fa := ZF.finite_product_l pairs zf hw fd n.small ad
  refine ⟨Y,?_,ZF.finite_subset_l pairs zf (ZF.finite_product_l pairs zf hw fe fa be)
    (fun u h => ((cut u).mp h).1)⟩
  intro u
  refine ⟨fun h => ((cut u).mp h).2,fun h => (cut u).mpr ⟨?_,h⟩⟩
  obtain_dep ⟨i,hi,f,X,if',strip,x,hx,key⟩ := h
  have eq := (p i (ei i hi)).choose_spec.2.2 f if'
  subst f
  have pr := row_profile Z p (ei _ hi)
  obtain_dep ⟨j,hj,t,ht,jt⟩ := (strip_read Z pr n dj strip x).mp hx
  exact (be u).mpr ⟨i,hi,x,(ad x).mpr
    ⟨j,hj,t,part_le (term_le Z pr n (dj j hj)) _ ht,jt⟩,key⟩

def gridTotal (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D) :=
  size Z hw (grid_strip_exists Z p n ei dj fe fd).choose_spec.2

theoremₛ grid_total_spec :
    GridTotal_d pairs E D G n.val (gridTotal Z p n ei dj fe fd).val :=
  ⟨_,(grid_strip_exists Z p n ei dj fe fd).choose_spec.1,size_spec _⟩

theoremₛ grid_total_eq (t : GridTotal_d pairs E D G n.val k) :
    (gridTotal Z p n ei dj fe fd).val = k := by
  obtain_dep ⟨X,a,hx⟩ := grid_total_spec Z p n ei dj fe fd
  obtain_dep ⟨Y,b,hy⟩ := t
  have e := Z.1.eq_of_same_members X Y fun x => (a x).trans (b x).symm
  subst Y
  exact hx.1.eq_of_equinumerous zf pairs hy.1 (hx.2.trans zf pairs (hy.2.symm zf pairs))

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
