import Formalizations.UniversalNull.MergeCylinder
import Formalizations.UniversalNull.TupleTag

/-! A cell of a single input specifies the unary key and a finite
prefix of its payload. The same cell can be used to pin a forest or
to restrict a track of the packed random real. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate KeyTube_d / keyTube_m (w P k n a A) in M using I₀ :=
  ⟪∀ y, y ∈ A ↔ y ∈ P ∧ ∃ x ∈ P, unary_sat_l(w,k,x,y) ∧ CantorMass.agree_sat_l(n,a,x)⟫
set_predicate KeyCell_d / keyCell_m (w P A) in M using I₀ :=
  ⟪∃ k ∈ w, ∃ n ∈ w, ∃ a ∈ P, KeyTube_d(w,P,k,n,a,A)⟫
set_predicate Color_d / color_m (w P A p t) in M using I₀ :=
  ⟪∀ y ∈ A, ∀ k ∈ w, ∀ x ∈ P, unary_sat_l(w,k,x,y) → Forest.label_sat_l(p,k,x,t)⟫
set_predicate Pins_d / pins_m (w P K Q S p) in M using I₀ :=
  ⟪∀ c ∈ S, ∀ A, entry_sat_l(c,A,Q) → ∃ t ∈ K, Color_d(w,P,A,p,t)⟫
set_predicate CellRow_d / cellRow_m (w P E Q) in M using I₀ :=
  ⟪(∃ H, Formula.satisfies_isPowerSet_iff(H,P) ∧ Formula.satisfies_isFunctionFromTo_iff(Q,E,H)) ∧
    (∀ c A, entry_sat_l(c,A,Q) → KeyCell_d(w,P,A)) ∧
    ∀ c d A B x, entry_sat_l(c,A,Q) → entry_sat_l(d,B,Q) → x ∈ A → x ∈ B → c = d⟫
end

theoremₛ key_tube (w P k n a : M.Domain) :
    ∃ A, KeyTube_d pairs w P k n a A := by
  obtainₛ A,cut := ⟪y ∈ P | ∃ x ∈ P, unary_sat_l(w,k,x,y) ∧ CantorMass.agree_sat_l(n,a,x)⟫ using pairs
  exact ⟨A,cut⟩

include hw py

theoremₛ cell_clopen (hk : M.mem k w) (hn : M.mem n w)
    (cell : KeyTube_d pairs w P k n a A) : Clopen_d M w P A := by
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 k hk
  obtain_dep ⟨I,cyl⟩ := tube Z P n a
  refine push_clopen Z hw py hj (a := k) ?_ (clopen_tube hn cyl)
  intro y
  rw [cell y]
  constructor
  · rintro ⟨hy,x,hx,⟨l,_,sl,tx⟩,ag⟩
    have eq := Z.1.eq_of_same_members l j (fun z => (sl z).trans (sj z).symm)
    exact ⟨hy,x,(cyl x).mpr ⟨hx,ag⟩,eq ▸ tx⟩
  rintro ⟨hy,x,hx,tx⟩
  exact ⟨hy,x,((cyl x).mp hx).1,⟨j,hj,sj,tx⟩,((cyl x).mp hx).2⟩

theoremₛ cell_point (hk : M.mem k w) (ha : M.mem a P)
    (cell : KeyTube_d pairs w P k n a A) : ∃ y, M.mem y A := by
  obtain_dep ⟨y,hy,uy⟩ := unary_make Z hw py hk a
  exact ⟨y,(cell y).mpr ⟨hy,a,ha,uy,agree_self n a⟩⟩

theoremₛ cell_iff (hk : M.mem k w) (cell : KeyTube_d pairs w P k n a A)
    (hu : M.mem u w) (hx : M.mem x P) (hy : M.mem y P) (xy : Unary_d pairs w u x y) :
    M.mem y A ↔ u = k ∧ Agree_d M n a x := by
  constructor
  · intro h
    obtain_dep ⟨_,z,hz,zy,ag⟩ := (cell y).mp h
    obtain ⟨eq,rfl⟩ := unary_decode Z hw py hu hk hx hz xy zy
    exact ⟨eq,ag⟩
  rintro ⟨rfl,ag⟩
  exact (cell y).mpr ⟨hy,x,hx,xy,ag⟩

theoremₛ color_iff (hk : M.mem k w) (cell : KeyTube_d pairs w P k n d A) :
    Color_d pairs w P A p t ↔ ConstantOn_d M P k n d p t := by
  constructor
  · intro col x hx ag
    obtain_dep ⟨y,hy,uy⟩ := unary_make Z hw py hk x
    exact col y ((cell y).mpr ⟨hy,x,hx,uy,ag⟩) k hk x hx uy
  intro con y hy u hu x hx uy
  obtain ⟨rfl,ag⟩ := (cell_iff Z hw py hk cell hu hx ((cell y).mp hy).1 uy).mp hy
  exact con x hx ag

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
