import TowerDiagram

/-! Partial paths, comparisons and interpolation on infinite supports. -/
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

/-- A family of partial paths through the finite orders of heights H.
Paths are coded as triples, including the index. -/
structure Paths (M : Structure.{u}) (H R : M.Domain) : Prop where
  unique : ∀ i n x y, Node_d M R i n x → Node_d M R i n y → x = y
  slot : ∀ i n x, Node_d M R i n x → ∃ h, Entry_d M n h H ∧ M.mem x h

abbrev Coordinate (M : Structure.{u}) := M.Domain → M.Domain → Prop
abbrev graph (M : Structure.{u}) (f : M.Domain) : Coordinate M :=
  fun n x => Entry_d M n x f

def Single (M : Structure.{u}) (P : Coordinate M) : Prop :=
  ∀ n x y, P n x → P n y → x = y

def Under (I : kpair_convention_l.Interpretation M) (w s : M.Domain) (P Q : Coordinate M) : Prop :=
  Along I w s (fun n => ∃ x y, P n x ∧ Q n y ∧ M.MemberSubset x y)

def Cross (I : kpair_convention_l.Interpretation M) (w s p A R : M.Domain) : Prop :=
  ∀ i j, M.mem i p → M.mem j p → Under I w s (Seen_d M A i) (Node_d M R j)

def Interpolates (I : kpair_convention_l.Interpretation M) (w s p A R : M.Domain) : Prop :=
  ∃ t d, Sp_inf_d I w t ∧ Fe_subset_d I w t s ∧ M.IsSetFunction I d ∧
    (∀ n x, Entry_d M n x d → M.mem x w) ∧
    (∀ i, M.mem i p → Under I w t (Seen_d M A i) (graph M d)) ∧
    ∀ j, M.mem j p → Under I w t (graph M d) (Node_d M R j)

variable {P' Q' R' : Coordinate M}
theoremₛ Under.trans (hw : M.IsOmega w) (single : Single M Q')
    (a : Under pairs w s P' Q') (b : Under pairs w s Q' R') : Under pairs w s P' R' := by
  apply Along.mono Z (Along.both Z hw a b)
  rintro n ⟨⟨x,y,px,qy,xy⟩,u,z,qu,rz,uz⟩
  have eq := single n y u qy qu
  subst u
  exact ⟨x,z,px,rz,fun k hk => uz k (xy k hk)⟩

theoremₛ Under.restrict (hw : M.IsOmega w) (h : Under pairs w s P' Q') (le : fe t s) :
    Under pairs w t P' Q' := Along.restrict Z hw h le

theoremₛ Cross.restrict (hw : M.IsOmega w) (h : Cross pairs w s p A R) (le : fe t s) :
    Cross pairs w t p A R := fun i j hi hj => Under.restrict Z hw (h i j hi hj) le

theoremₛ Interpolates.of_refinement (hw : M.IsOmega w) (st : fe t s)
    (h : Interpolates pairs w t p A R) : Interpolates pairs w s p A R := by
  obtain_dep ⟨U,d,hu,ut,rest⟩ := h
  exact ⟨U,d,hu,fe_subset_trans_l pairs zf hw ut st,rest⟩

theoremₛ Paths.nat (hw : M.IsOmega w) (fh : func H w w) (paths : Paths M H R)
    (v : Node_d M R i n x) : M.mem n w ∧ M.mem x w := by
  obtain_dep ⟨h,nh,xh⟩ := paths.slot i n x v
  exact ⟨fh.input_mem_of_pairMember nh,
    (hw.isOrdinal kp).transitive h (fh.output_mem_of_pairMember nh) x xh⟩

/-- Pack a definable family of partial functions without making choices
off their domains. This also works when the slot order is empty. -/
theoremₛ path_family {q : Unary M} (hw : M.IsOmega w) (fh : func H w w)
    (make : ∀ X, ∃ R, ∀ z, M.mem z R ↔ M.mem z X ∧ ∃ i n x, Vertex_d M z i n x ∧ q i n x)
    (slot : ∀ i n x, q i n x → ∃ h, ent n h H ∧ M.mem x h)
    (single : ∀ i n x y, q i n x → q i n y → x = y) (p : M.Domain) :
    ∃ R, Paths M H R ∧ ∀ i n x, M.mem i p → (Node_d M R i n x ↔ q i n x) := by
  obtainₛ Y,box := ⟪w × w⟫ using pairs
  obtainₛ X,pr := ⟪p × Y⟫ using pairs
  obtain_dep ⟨R,read⟩ := make X
  have get i n x (v : Node_d M R i n x) : q i n x := by
    obtain_dep ⟨z,hz,c⟩ := v
    obtain_dep ⟨_,j,m,y,d,r⟩ := (read z).mp hz
    obtain ⟨rfl,rfl,rfl⟩ := vertex_inj c d
    exact r
  refine ⟨R,⟨fun i n x y a b => single i n x y (get i n x a) (get i n y b),
    fun i n x a => slot i n x (get i n x a)⟩,fun i n x hi => ⟨get i n x,?_⟩⟩
  intro v
  obtain_dep ⟨h,nh,xh⟩ := slot i n x v
  obtain_dep ⟨b,c⟩ := (pairs).total n x
  obtain_dep ⟨z,d⟩ := (pairs).total i b
  have by' := (box b).mpr ⟨n,fh.input_mem_of_pairMember nh,x,
    (hw.isOrdinal kp).transitive h (fh.output_mem_of_pairMember nh) x xh,c⟩
  exact ⟨z,(read z).mpr ⟨(pr z).mpr ⟨i,hi,b,by',d⟩,i,n,x,⟨b,d,c⟩,v⟩,b,d,c⟩

theoremₛ slice (hw : M.IsOmega w) (fh : func H w w) (paths : Paths M H R) (i : M.Domain) :
    ∃ d, M.IsSetFunction pairs d ∧ graph M d = Node_d M R i := by
  obtainₛ W,box := ⟪w × w⟫ using pairs
  obtainₛ d,cut := ⟪z ∈ W | ∃ n x, kpair_sat_l(z,n,x) ∧ node_sat_l(R,i,n,x)⟫
  have iff' n x : ent n x d ↔ Node_d M R i n x := by
    constructor
    · rintro ⟨z,t,hz⟩
      obtain_dep ⟨_,m,y,u,h⟩ := (cut z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M t u
      exact h
    intro v
    obtain ⟨hn,hx⟩ := Paths.nat Z hw fh paths v
    obtain_dep ⟨z,c⟩ := (pairs).total n x
    exact ⟨z,c,(cut z).mpr ⟨(box z).mpr ⟨n,hn,x,hx,c⟩,n,x,c,v⟩⟩
  refine ⟨d,⟨?_,fun n x y a b => paths.unique i n x y ((iff' n x).mp a) ((iff' n y).mp b)⟩,
    funext fun n => funext fun x => propext (iff' n x)⟩
  intro z hz
  obtain_dep ⟨_,n,x,c,_⟩ := (cut z).mp hz
  exact ⟨n,x,c⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
