import MorassTwoCapProduct

/-! # Lifting an entire table of ordinary arrows

Keep the levels of V. For each ordinary arrow f : a → b use all
admissible endpoint labels up to b. The same coding space is used
at every stage, including limits.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate CapLeg_d / morassTwoCapLeg_m (V W K i j b m) in M :=
  ⟪m ∈ K ∧ ∃ a A f t, Cell_d(V,i,a,A) ∧ Map_d(V,i,j,f) ∧
    Cap_d(a,b,f,t) ∧ CapCode_d(W,a,b,f,t,m)⟫

set_predicate CapCell_d / morassTwoCapCell_m (V W K j b B) in M :=
  ⟪(∃ A, Cell_d(V,j,b,A)) ∧ (∀ z ∈ B, ∃ i m, kpair_sat_l(z,i,m)) ∧
    ∀ i m, rd_entry0_sat_l(i,m,B) ↔ CapLeg_d(V,W,K,i,j,b,m)⟫

set_predicate CapTable_d / morassTwoCapTable_m (U V H W K) in M :=
  ⟪Table_d(U,H) ∧ ∀ j ∈ H, ∀ b B, Cell_d(U,j,b,B) → CapCell_d(V,W,K,j,b,B)⟫

theoremₛ cap_cell (st : Stage Z V H) (jh : M.mem j H) (W K : M.Domain) :
    ∃ b B, CapCell_d V W K j b B := by
  let I := pairs Z
  obtain ⟨b,_,c⟩ := st.cell jh
  obtainₛ X, add := ⟪H ∪ K⟫
  obtainₛ B, rel, read := ⟪i, m ∈ X | CapLeg_d(V,W,K,i,j,b,m)⟫ using I
  refine ⟨b,B,⟨_,c⟩,rel.1,fun i m => (read _ _).trans ⟨fun p => p.2.2,
    fun p => ⟨?_,(add _).mpr (.inr p.1),p⟩⟩⟩
  obtain ⟨_,_,_,_,_,_,l,_⟩ := p
  exact (add _).mpr (.inl (st.down jh l.1))

theoremₛ CapCell_d.eq (c₀ : CapCell_d V W K j b B) (st : Stage Z V H)
    (jh : M.mem j H) (d : CapCell_d V W K j c C) : b = c ∧ B = C := by
  obtain ⟨_,p⟩ := c₀.1
  obtain ⟨_,q⟩ := d.1
  obtain ⟨rfl,_⟩ := st.diag.1.eq jh p q
  exact ⟨rfl,cap_graph_ext Z c₀.2.1 d.2.1 fun i m =>
    (c₀.2.2 i m).trans (d.2.2 i m).symm⟩

theoremₛ cap_table (st : Stage Z V H) (W K : M.Domain) : ∃ U, CapTable_d U V H W K := by
  let I := pairs Z
  obtainₛ X, _range, U, fn, read := ⟪j ∈ H ↦ z | ∃ b B,
    kpair_sat_l(z,b,B) ∧ CapCell_d(V,W,K,j,b,B)⟫ using I
  case total =>
    intro j jh
    obtain ⟨b,B,c⟩ := cap_cell st jh W K
    obtain ⟨_,t⟩ := I.total b B
    exact ⟨_,_,_,t,c⟩
  case unique =>
    rintro j jh z z' ⟨_,_,q,c⟩ ⟨_,_,u,d⟩
    obtain ⟨rfl,rfl⟩ := c.eq st jh d
    exact kpair_unique_l M Z.1 q u
  have e {j b B} (c : Cell_d U j b B) : CapCell_d V W K j b B := by
    obtain ⟨_,t,h⟩ := c
    obtain ⟨_,_,_,q,m⟩ := (read _ _).mp t
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h q
    exact m
  refine ⟨U,⟨?_,fun _ jh _ _ _ _ a b => (e a).eq st jh (e b)⟩,fun _ _ _ _ => e⟩
  intro j jh
  obtain ⟨_,_,t⟩ := fn.2.2 _ jh
  obtain ⟨_,b,B,q,_⟩ := (read _ _).mp t
  exact ⟨b,B,_,t,q⟩

structure CapRows (Z : M.Models ZF) (D N U V H W K : M.Domain) : Prop where
  rows : TipRows Z D N
  st : Stage Z V H
  bound : NarrowLevels_d V H N
  pool : Space D N W K
  table : CapTable_d U V H W K

theoremₛ cap_rows (st : Stage Z V H) (on' : M.IsOrdinal N)
    (bound : NarrowLevels_d V H N) : ∃ D U W K, CapRows Z D N U V H W K := by
  obtain ⟨D,d⟩ := tip_table Z on'
  obtain ⟨W,K,space₀⟩ := space Z D N
  obtain ⟨U,u⟩ := cap_table st W K
  exact ⟨D,U,W,K,⟨on',d⟩,st,bound,space₀,u⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
