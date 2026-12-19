import MicroOrder

/-! # The internal recursion operator

At indices through ω use ω in its natural order. At every later
successor use the preceding row. At a proper limit take the union
of the preceding levels and their orders. The union clause also
makes the operator total on histories with a malformed final value. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

set_predicate Table_d / table_m (F γ U L) in M :=
  ⟪∃ w, Rd_entry_d(γ,w,F) ∧ kpair_sat_l(w,U,L)⟫

set_predicate BaseOrder_d / baseOrder_m (ω L) in M :=
  ⟪Graph_d(L) ∧ (∀ x y, Rd_entry_d(x,y,L) ↔ x ∈ ω ∧ y ∈ ω ∧ x ∈ y)⟫

set_predicate LastRow_d / lastRow_m (F γ U L) in M :=
  ⟪∃ δ, Formula.satisfies_isSuccessor_iff(γ,δ) ∧
    Formula.satisfies_isOrdinal_iff(δ) ∧ Table_d(F,δ,U,L)⟫

set_predicate Pool_d / pool_m (F V N) in M :=
  ⟪(∀ x, x ∈ V ↔ ∃ δ U L, Table_d(F,δ,U,L) ∧ x ∈ U) ∧
    Graph_d(N) ∧ ∀ x y, Rd_entry_d(x,y,N) ↔ x ∈ V ∧ y ∈ V ∧
      ∃ δ U L, Table_d(F,δ,U,L) ∧ x ∈ U ∧ y ∈ U ∧ Rd_entry_d(x,y,L)⟫

set_predicate Form_d / form_m (ω F γ V N) in M :=
  ⟪(ω ∉ γ ∧ Same_d(V,ω) ∧ BaseOrder_d(ω,N)) ∨
    (ω ∈ γ ∧ ((∃ U L, LastRow_d(F,γ,U,L) ∧ Next_d(U,V) ∧ Sorted_d(U,L,V,N)) ∨
      (¬ (∃ U L, LastRow_d(F,γ,U,L)) ∧ Pool_d(F,V,N))))⟫

set_predicate Oper_d / oper_m (ω F w) in M :=
  ⟪∃ γ V N, (∀ i, i ∈ γ ↔ ∃ x, Rd_entry_d(i,x,F)) ∧
    Form_d(ω,F,γ,V,N) ∧ kpair_sat_l(w,V,N)⟫

theoremₛ Table_d.unique (h : Table_d F γ U L) (Z : M.Models ZF)
    (fn : M.IsSetFunction (pairs Z) F) (g : Table_d F γ V N) : U = V ∧ L = N := by
  obtain ⟨w,a,k⟩ := h
  obtain ⟨v,b,l⟩ := g
  obtain rfl := fn.2 _ _ _ a b
  exact kpair_injective_l M k l

theoremₛ LastRow_d.unique (h : LastRow_d F γ U L) (Z : M.Models ZF)
    (fn : M.IsSetFunction (pairs Z) F) (g : LastRow_d F γ V N) : U = V ∧ L = N := by
  obtain ⟨δ,s,d,t⟩ := h
  obtain ⟨η,r,_,p⟩ := g
  obtain rfl := s.predecessor_eq Z.1 d r
  exact t.unique Z fn p

theoremₛ base_order_ex (Z : M.Models ZF) (ω : M.Domain) : ∃ L, BaseOrder_d ω L := by
  let I := pairs Z
  obtainₛ L, g, h := ⟪x, y ∈ ω | x ∈ y⟫ using I
  exact ⟨L,g.1,h⟩

theoremₛ BaseOrder_d.unique (h : BaseOrder_d ω L) (Z : M.Models ZF)
    (g : BaseOrder_d ω N) : L = N :=
  h.1.eq Z g.1 fun x y => (h.2 x y).trans (g.2 x y).symm

theoremₛ pool_ex (Z : M.Models ZF) (F : M.Domain) : ∃ V N, Pool_d F V N := by
  let I := pairs Z
  obtain ⟨T,tc⟩ := ZF.tc_exists_l I Z F
  obtainₛ V, r := ⟪x ∈ T | ∃ δ U L, Table_d(F,δ,U,L) ∧ x ∈ U⟫
  obtainₛ N, g, k := ⟪x, y ∈ V | ∃ δ U L,
    Table_d(F,δ,U,L) ∧ x ∈ U ∧ y ∈ U ∧ Rd_entry_d(x,y,L)⟫ using I
  refine ⟨V,N,fun x => (r x).trans ⟨And.right,fun a => ⟨?_,a⟩⟩,g.1,k⟩
  obtain ⟨δ,U,L,⟨w,e,p⟩,m⟩ := a
  have wt := (rd_entry_transitive_l tc.1 tc.2.1 e).2
  exact tc.1 _ (p.mem_l M tc.1 wt).1 x m

theoremₛ Pool_d.unique (h : Pool_d F U L) (Z : M.Models ZF)
    (g : Pool_d F V N) : U = V ∧ L = N := by
  obtain rfl := Z.1.eq_of_same_members U V fun x => (h.1 x).trans (g.1 x).symm
  exact ⟨rfl,h.2.1.eq Z g.2.1 fun x y => (h.2.2 x y).trans (g.2.2 x y).symm⟩

theoremₛ form_ex (Z : M.Models ZF) (ω F γ : M.Domain) : ∃ V N, Form_d ω F γ V N := by
  classical
  by_cases lt : M.mem ω γ
  · by_cases last : ∃ U L, LastRow_d F γ U L
    · obtain ⟨U,L,d⟩ := last
      obtain ⟨V,h⟩ := next_ex Z U
      obtain ⟨N,g⟩ := sorted_ex Z U L V
      exact ⟨V,N,.inr ⟨lt,.inl ⟨U,L,d,h,g⟩⟩⟩
    obtain ⟨V,N,g⟩ := pool_ex Z F
    exact ⟨V,N,.inr ⟨lt,.inr ⟨last,g⟩⟩⟩
  obtain ⟨L,h⟩ := base_order_ex Z ω
  exact ⟨ω,L,.inl ⟨lt,rfl,h⟩⟩

theoremₛ Form_d.unique (h : Form_d ω F γ V N) (Z : M.Models ZF)
    (fn : M.IsSetFunction (pairs Z) F) (g : Form_d ω F γ Y R) : V = Y ∧ N = R := by
  rcases h with ⟨n,rfl,a⟩|⟨p,h⟩
  · rcases g with ⟨_,rfl,b⟩|⟨p,_⟩
    · exact ⟨rfl,a.unique Z b⟩
    exact (n p).elim
  obtain ⟨_,g⟩ := g.resolve_left fun a => a.1 p
  rcases h with ⟨U,L,v,d,a⟩|⟨n,a⟩
  · obtain ⟨W,Q,u,f,b⟩ := g.resolve_right fun c => c.1 ⟨U,L,v⟩
    obtain ⟨rfl,rfl⟩ := v.unique Z fn u
    obtain rfl := d.unique Z f
    exact ⟨rfl,a.unique Z b⟩
  exact a.unique Z (g.resolve_left fun ⟨U,L,l,_⟩ => n ⟨U,L,l⟩).2

theoremₛ oper_total (Z : M.Models ZF) (ω : M.Domain) :
    M.IsClassFunctionOnTransfiniteSequences (pairs Z) (Oper_d ω) := by
  rintro F ⟨γ,_,fn,dom⟩
  obtain ⟨V,N,g⟩ := form_ex Z ω F γ
  obtain ⟨w,k⟩ := (pairs Z).total V N
  refine ⟨w,⟨γ,V,N,dom,g,k⟩,?_⟩
  rintro v ⟨δ,U,L,d,f,p⟩
  obtain rfl := Z.1.eq_of_same_members γ δ fun x => (dom x).trans (d x).symm
  obtain ⟨rfl,rfl⟩ := g.unique Z fn f
  exact kpair_unique_l M Z.1 p k


end InfinitaryCombinatorics.Jensen.Fine
