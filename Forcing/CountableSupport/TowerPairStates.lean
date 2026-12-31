import TowerColor
import TowerTables

/-! Finite diagrams of vertex bounds and pair prices for the asymmetric cut. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

namespace Pairs

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Alphabet_d / alphabet_m (H n X) in M using I :=
  ⟪∃ h B K, entry_sat_l(n,h,H) ∧ Formula.satisfies_isFunctionSpace_iff(B,h,h) ∧
    Formula.satisfies_isFunctionSpace_iff(K,h,B) ∧ Formula.satisfies_isCartesianProduct_iff(X,B,K)⟫

def Space (I : kpair_convention_l.Interpretation M) (H D : M.Domain) : Prop :=
  ∀ n h X, Entry_d M n h H →
    (Cell_d M D n X ↔ ∃ v G B, KPair_d M X v G ∧ M.IsSetFunctionFromTo I v h h ∧
      M.IsFunctionSpace I B h h ∧ M.IsSetFunctionFromTo I G h B)

theoremₛ space (hw : M.IsOmega w) (fh : func H w w) :
    ∃ D, Fibres pairs w D ∧ Space pairs H D := by
  let ρ := (Definable.nilEnv w).push H
  let φ : BinarySchema 1 := {
    code := closedₛ alphabet_m (.bound 2) (.bound 1) .newest }
  have rel n X : φ.denote ρ n X ↔ Alphabet_d pairs H n X :=
    readₛ alphabet_sat_l pairs Z.1 ((ρ.push n).push X)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,D,fn,all⟩ := ZFC.collect_choice_l pairs Z φ ρ w (by
    intro n hn
    obtain_dep ⟨h,_,nh⟩ := fh.2.2 n hn
    obtainₛ B,r := ⟪h ⟶ h⟫ using pairs
    obtainₛ K,u := ⟪h ⟶ B⟫ using pairs
    obtainₛ X,pr := ⟪B × K⟫ using pairs
    exact ⟨X,(rel n X).mpr ⟨h,B,K,nh,r,u,pr⟩⟩)
  refine ⟨D,⟨⟨fn.1,fn.2.1⟩,?_⟩,?_⟩
  · intro n X nx
    obtain_dep ⟨h,B,K,nh,r,u,pr⟩ := (rel n X).mp (all n X nx)
    have hh := fh.output_mem_of_pairMember nh
    have small := Narrow.finite_words Z hw hh hh r
    apply ZF.finite_product_l pairs zf hw small _ pr
    obtainₛ Y,box := ⟪h × B⟫ using pairs
    obtainₛ P,power := ⟪𝒫(Y)⟫
    have tiny := ZF.finite_product_l pairs zf hw (show fin h from ⟨h,hh,self_card Z h⟩) small box
    apply ZF.finite_subset_l pairs zf (ZF.finite_power_l zf pairs hw tiny power)
    intro g hg
    have fg := (u g).mp hg
    apply (power g).mpr
    intro z hz
    obtain_dep ⟨i,f,c⟩ := fg.1.1 z hz
    have e : ent i f g := ⟨z,c,hz⟩
    exact (box z).mpr ⟨i,fg.input_mem_of_pairMember e,f,fg.output_mem_of_pairMember e,c⟩
  intro n h X nh
  obtain_dep ⟨Y,_,ny⟩ := fn.2.2 n (fh.input_mem_of_pairMember nh)
  obtain_dep ⟨a,B,K,na,r,u,pr⟩ := (rel n Y).mp (all n Y ny)
  have eq := fh.1.2 n a h na nh
  subst a
  constructor
  · rintro ⟨U,nu,xu⟩
    obtain_dep ⟨v,hv,G,hg,c⟩ := (pr X).mp (fn.1.2 n U Y nu ny ▸ xu)
    exact ⟨v,G,B,c,(r v).mp hv,r,(u G).mp hg⟩
  rintro ⟨v,G,L,c,fv,sp,fg⟩
  have eq := Z.1.eq_of_same_members L B fun f => (sp f).trans (r f).symm
  subst L
  exact ⟨Y,ny,(pr X).mpr ⟨v,(r v).mpr fv,G,(u G).mpr fg,c⟩⟩

section
variable (M : Structure.{u})

/-- Index the right endpoints by the color on each pair. -/
set_predicate Price_d / price_m (C e R i j n c) in M :=
  ⟪∃ l z, seen_sat_l(C,j,i,l) ∧ entry_sat_l(l,z,e) ∧ node_sat_l(R,z,n,c)⟫

set_predicate Rises_d / rises_m (v d) in M :=
  ⟪∀ x a b, entry_sat_l(x,a,v) → entry_sat_l(x,b,d) → a ⊆ b⟫

/-- At most one endpoint may exceed the edge label. -/
set_predicate Fits_d / fits_m (k G d) in M :=
  ⟪∀ x y a b c, x ∈ y → y ⊆ k → entry_sat_l(x,a,d) → entry_sat_l(y,b,d) →
    seen_sat_l(G,y,x,c) → (a ⊆ c ∨ b ⊆ c)⟫

set_predicate Valid_d / valid_m (k v G) in M :=
  ⟪(∀ x a, entry_sat_l(x,a,v) → a ⊆ k) ∧ entry_sat_l(k,k,v) ∧ Fits_d(k,G,v)⟫

set_predicate Extends_d / extends_m (k l c v G u J) in M :=
  ⟪Rises_d(v,u) ∧ Tables.copy_sat_l(k,G,J) ∧ entry_sat_l(k,l,u) ∧ seen_sat_l(J,l,k,c)⟫

set_predicate Start_d / start_m (A i n X) in M :=
  ⟪∃ k v G, seen_sat_l(A,i,n,k) ∧ kpair_sat_l(X,v,G) ∧ Valid_d(k,v,G)⟫

set_predicate Join_d / join_m (A C e R i j n X Y) in M :=
  ⟪∃ k l c v G u J, seen_sat_l(A,i,n,k) ∧ seen_sat_l(A,j,n,l) ∧ k ∈ l ∧
    Price_d(C,e,R,i,j,n,c) ∧ kpair_sat_l(X,v,G) ∧ kpair_sat_l(Y,u,J) ∧ Extends_d(k,l,c,v,G,u,J)⟫

set_predicate Allow_d / allow_m (A F i n d) in M :=
  ⟪∃ X k v G, seen_sat_l(F,i,n,X) ∧ seen_sat_l(A,i,n,k) ∧ kpair_sat_l(X,v,G) ∧
    Rises_d(v,d) ∧ Fits_d(k,G,d)⟫
end

theoremₛ price_single (color : Colors pairs p κ C) (down : Down pairs w s p R κ e)
    (paths : Paths M H R) (a : Price_d M C e R i j n x) (b : Price_d M C e R i j n y) :
    x = y := by
  obtain_dep ⟨l,u,il,lu,ux⟩ := a
  obtain_dep ⟨k,v,ik,kv,vy⟩ := b
  have eq := color.single j i l k il ik
  subst k
  have same := down.fn.1.2 l u v lu kv
  subst v
  exact paths.unique u n x y ux vy

theoremₛ prices (color : Colors pairs p κ C) (down : Down pairs w s p R κ e)
    (cross : Cross pairs w s p A R) (ha : M.mem a p) (hj : M.mem j p) (ij : M.mem i j) :
    Under pairs w s (Seen_d M A a) (Price_d M C e R i j) := by
  obtain_dep ⟨l,hl,il⟩ := color.label i j hj ij
  obtain_dep ⟨z,hz,lz⟩ := down.fn.2.2 l hl
  apply Along.mono Z (cross a z ha hz)
  rintro n ⟨x,y,ax,zy,xy⟩
  exact ⟨x,y,ax,⟨l,z,il,lz,zy⟩,xy⟩

theoremₛ copy_label (cp : Tables.Copy_d M k G J) (yk : sub y k)
    (price : Seen_d M G y x c) : Seen_d M J y x c := by
  obtain_dep ⟨f,yf,xc⟩ := price
  exact ⟨f,cp y f yk yf,xc⟩

theoremₛ same_label (sp : M.IsFunctionSpace pairs B h h) (fg : func G h B)
    (a : Seen_d M G y x c) (b : Seen_d M G y x d) : c = d := by
  obtain_dep ⟨f,yf,xc⟩ := a
  obtain_dep ⟨g,yg,xd⟩ := b
  have eq := fg.1.2 y f g yf yg
  subst g
  exact ((sp f).mp (fg.output_mem_of_pairMember yf)).1.2 x c d xc xd

end Pairs

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
