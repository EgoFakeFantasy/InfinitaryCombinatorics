import Formalizations.UniversalNull.GridStrip

/-! Swap the two indices by an internal bijection of the triples counted in the digit sums. -/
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
variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)

variable (M : Structure.{u}) in
set_predicate Axes_d / axes_m (u v) in M :=
  ⟪∃ i j t x y, kpair_sat_l(u,i,x) ∧ kpair_sat_l(x,j,t) ∧
    kpair_sat_l(v,j,y) ∧ kpair_sat_l(y,i,t)⟫

variable (M : Structure.{u}) in
set_predicate Transposed_d / transposed_m (I J G H) in M :=
  ⟪∀ i ∈ I, ∀ j ∈ J, ∀ f g r, entry_sat_l(i,f,G) → entry_sat_l(j,g,H) →
    (entry_sat_l(j,r,f) ↔ entry_sat_l(i,r,g))⟫

theorem axes_symm (h : Axes_d M u v) : Axes_d M v u :=
  h.elim fun i ⟨j,t,x,y,ix,jt,jy,it⟩ => ⟨j,i,t,y,x,jy,it,ix,jt⟩

include Z in
theoremₛ axes_unique (h : Axes_d M u v) (a : Axes_d M u x) : v = x := by
  obtain_dep ⟨i,j,t,c,d,ic,jt,jd,it⟩ := h
  obtain_dep ⟨k,l,s,e,f,ke,ls,lf,ks⟩ := a
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ic ke
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M jt ls
  obtain rfl := (pairs).unique it ks
  exact (pairs).unique jd lf

include Z in
theoremₛ axes_equiv
    (forward : ∀ u, M.mem u X → ∃ v, M.mem v Y ∧ Axes_d M u v)
    (back : ∀ v, M.mem v Y → ∃ u, M.mem u X ∧ Axes_d M v u) :
    M.Equinumerous pairs X Y := by
  obtainₛ f,ff,read := ⟪u ∈ X ↦ v ∈ Y | axes_sat_l(u,v)⟫ using pairs
  case unique => exact fun _ _ _ _ => axes_unique Z
  case bound =>
    intro u v hu uv
    obtain_dep ⟨b,hb,ub⟩ := forward _ hu
    exact axes_unique Z ub uv ▸ hb
  refine ⟨f,⟨ff,?_⟩,?_⟩
  · intro a b v av bv
    exact axes_unique Z (axes_symm ((read _ _).mp av).2) (axes_symm ((read _ _).mp bv).2)
  intro v hv
  obtain_dep ⟨u,hu,vu⟩ := back v hv
  exact ⟨u,hu,(read _ _).mpr ⟨hu,axes_symm vu⟩⟩

variable (q' : Profiles_d pairs w J I H)
    (tr : Transposed_d M I J G H)

include Z q' tr ei dj fe in
theoremₛ turn_axes (left : GridStrip_d (M := M) E D G n.val X)
    (right : GridStrip_d (M := M) D E H n.val Y) (hu : M.mem u X) :
    ∃ v, M.mem v Y ∧ Axes_d M u v := by
  obtain_dep ⟨i,hi,f,A,if',strip,x,xa,ix⟩ := (left u).mp hu
  obtain_dep ⟨j,hj,r,k,jr,nk,t,tk,jt⟩ := (strip x).mp xa
  have pr := row_profile Z q' (dj _ hj)
  have jg := row_entry Z q' (dj _ hj)
  have ir := (tr i (ei _ hi) j (dj _ hj) _ _ r if' jg).mp jr
  obtain_dep ⟨B,cut,_⟩ := strip_exists Z pr n ei fe
  obtain_dep ⟨y,it⟩ := (pairs).total i t
  obtain_dep ⟨v,jy⟩ := (pairs).total j y
  exact ⟨v,(right v).mpr ⟨j,hj,_,B,jg,cut,y,(cut y).mpr ⟨i,hi,r,k,ir,nk,t,tk,it⟩,jy⟩,
    i,j,t,x,y,ix,jt,jy,it⟩

include tr in
theoremₛ grid_transpose :
    gridTotal Z p n ei dj fe fd = gridTotal Z q' n dj ei fd fe := by
  obtain_dep ⟨X,a,hx⟩ := grid_total_spec Z p n ei dj fe fd
  obtain_dep ⟨Y,b,hy⟩ := grid_total_spec Z q' n dj ei fd fe
  have back : Transposed_d M J I H G :=
    fun j hj i hi g f r jg fi => (tr i hi j hj f g r fi jg).symm
  have eq := axes_equiv Z (fun _ => turn_axes Z n ei dj fe q' tr a b)
    (fun _ => turn_axes Z n dj ei fd p back b a)
  exact Mesh.ext (hx.1.eq_of_equinumerous zf pairs hy.1
    ((hx.2.trans zf pairs eq).trans zf pairs (hy.2.symm zf pairs)))

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
