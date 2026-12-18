import TowerSelection

/-! Unary requests and binary coherence on finite fibres.
Coding the constraints as sets keeps the recursion rule uniform. -/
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

section
variable (M : Structure.{u})

set_predicate Seen_d / seen_m (F i n x) in M :=
  ⟪∃ f, entry_sat_l(i,f,F) ∧ entry_sat_l(n,x,f)⟫

set_predicate Vertex_d / vertex_m (z i n x) in M :=
  ⟪∃ b, kpair_sat_l(z,i,b) ∧ kpair_sat_l(b,n,x)⟫

set_predicate Node_d / node_m (Q i n x) in M :=
  ⟪∃ z ∈ Q, Vertex_d(z,i,n,x)⟫

set_predicate Edge_d / edge_m (R i j n x y) in M :=
  ⟪∃ z b, Vertex_d(z,i,n,x) ∧ Vertex_d(b,j,n,y) ∧ entry_sat_l(z,b,R)⟫
end

abbrev Unary (M : Structure.{u}) := M.Domain → M.Domain → M.Domain → Prop
abbrev Binary (M : Structure.{u}) :=
  M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop

/-- All parameters of these relations are sets of the ground model. -/
structure Represents (M : Structure.{u}) (p D Q R : M.Domain)
    (q : Unary M) (r : Binary M) : Prop where
  unary : ∀ i n x, M.mem i p → Cell_d M D n x → (Node_d M Q i n x ↔ q i n x)
  binary : ∀ i j n x y, M.mem i p → M.mem j p → Cell_d M D n x → Cell_d M D n y →
    (Edge_d M R i j n x y ↔ r i j n x y)

theorem vertex_inj {i' n' x' : M.Domain} (a : Vertex_d M z i n x) (b : Vertex_d M z i' n' x') :
    i = i' ∧ n = n' ∧ x = x' := by
  obtain_dep ⟨v,hv,c⟩ := a
  obtain_dep ⟨u,hu,d⟩ := b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hv hu
  exact ⟨rfl,kpair_injective_l M c d⟩

theoremₛ vertices (spaces : Fibres pairs w D) (p : M.Domain) :
    ∃ X, ∀ i n x, M.mem i p → Cell_d M D n x → ∃ z, M.mem z X ∧ Vertex_d M z i n x := by
  obtain_dep ⟨R,ran⟩ := ZF.exists_range_of_setFunction zf pairs spaces.1.1 spaces.1.2
  obtainₛ U,un := ⟪⋃R⟫
  obtainₛ W,box := ⟪w × U⟫ using pairs
  obtainₛ X,pr := ⟪p × W⟫ using pairs
  refine ⟨X,?_⟩
  rintro i n x hi ⟨A,na,xa⟩
  obtain_dep ⟨b,c⟩ := (pairs).total n x
  obtain_dep ⟨z,d⟩ := (pairs).total i b
  exact ⟨z,(pr z).mpr ⟨i,hi,b,(box b).mpr ⟨n,(spaces.1.2 n).mpr ⟨A,na⟩,
    x,(un x).mpr ⟨A,(ran A).mpr ⟨n,na⟩,xa⟩,c⟩,d⟩,b,d,c⟩

theoremₛ diagram {q : Unary M} {r : Binary M} (spaces : Fibres pairs w D)
    (nodes : ∀ X, ∃ Q, ∀ z, M.mem z Q ↔ M.mem z X ∧ ∃ i n x, Vertex_d M z i n x ∧ q i n x)
    (edges : ∀ Y, ∃ R, ∀ b, M.mem b R ↔ M.mem b Y ∧ ∃ u v, KPair_d M b u v ∧
      ∃ i j n x y, Vertex_d M u i n x ∧ Vertex_d M v j n y ∧ r i j n x y) :
    ∃ Q R, Represents M p D Q R q r := by
  obtain_dep ⟨X,all⟩ := vertices Z spaces p
  obtainₛ Y,box := ⟪X × X⟫ using pairs
  obtain_dep ⟨Q,hq⟩ := nodes X
  obtain_dep ⟨R,hr⟩ := edges Y
  refine ⟨Q,R,?_,?_⟩
  · intro i n x hi cx
    constructor
    · rintro ⟨z,hz,c⟩
      obtain_dep ⟨_,j,m,y,d,a⟩ := (hq z).mp hz
      obtain ⟨rfl,rfl,rfl⟩ := vertex_inj c d
      exact a
    intro a
    obtain_dep ⟨z,hz,c⟩ := all i n x hi cx
    exact ⟨z,(hq z).mpr ⟨hz,i,n,x,c,a⟩,c⟩
  intro i j n x y hi hj cx cy
  constructor
  · rintro ⟨u,v,c,d,b,t,hb⟩
    obtain_dep ⟨_,a,e,t',k,l,m,f,g,c',d',h⟩ := (hr b).mp hb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M t t'
    obtain ⟨rfl,rfl,rfl⟩ := vertex_inj c c'
    obtain ⟨rfl,_,rfl⟩ := vertex_inj d d'
    exact h
  intro h
  obtain_dep ⟨u,hu,c⟩ := all i n x hi cx
  obtain_dep ⟨v,hv,d⟩ := all j n y hj cy
  obtain_dep ⟨b,t⟩ := (pairs).total u v
  exact ⟨u,v,c,d,b,t,(hr b).mpr ⟨(box b).mpr ⟨u,hu,v,hv,t⟩,u,v,t,i,j,n,x,y,c,d,h⟩⟩

/-- A partial family with pair constraints on a common support. Its
earlier members need only be defined almost everywhere on this support. -/
structure Traces (I : kpair_convention_l.Interpretation M) (w D α F s : M.Domain)
    (q : Unary M) (r : Binary M) : Prop where
  history : M.IsSetFunction I F ∧ M.IsDomainOf I α F
  functions : ∀ i f, Entry_d M i f F → M.IsSetFunction I f
  cells : ∀ i n x, Seen_d M F i n x → Cell_d M D n x
  good : ∀ i, M.mem i α → Along I w s (fun n => ∃ x, Seen_d M F i n x ∧ q i n x)
  links : ∀ i j, M.mem j α → M.mem i j → Along I w s
    (fun n => ∃ x y, Seen_d M F i n x ∧ Seen_d M F j n y ∧ r i j n x y)

variable {q' : Unary M} {r' : Binary M}
theoremₛ Traces.single (tr : Traces pairs w D α F s q' r')
    (a : Seen_d M F i n x) (b : Seen_d M F i n y) : x = y := by
  obtain_dep ⟨f,hf,nx⟩ := a
  obtain_dep ⟨g,hg,ny⟩ := b
  have eq := tr.history.1.2 i f g hf hg
  subst g
  exact (tr.functions i f hf).2 n x y nx ny

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
