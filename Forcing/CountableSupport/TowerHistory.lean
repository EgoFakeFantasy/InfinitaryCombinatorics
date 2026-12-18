import TowerDiagram

/-! A common support for a descending history of partial selectors. -/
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
variable (I : kpair_convention_l.Interpretation M)

set_predicate Row_d / row_m (w s D Q i f) in M using I :=
  ⟪∃ t, Formula.satisfies_isDomain_iff(t,f) ∧ sp_inf_sat_l(w,t) ∧ fe_subset_sat_l(w,t,s) ∧
    Formula.satisfies_isFunction_iff(f) ∧ (∀ n x, entry_sat_l(n,x,f) → cell_sat_l(D,n,x)) ∧
    ∃ A, finite_sat_l(w,A) ∧ ∀ n ∈ t, n ∉ A → ∃ x, entry_sat_l(n,x,f) ∧ node_sat_l(Q,i,n,x)⟫

set_predicate Next_d / next_m (w R i j f g) in M using I :=
  ⟪∃ a b, Formula.satisfies_isDomain_iff(a,f) ∧ Formula.satisfies_isDomain_iff(b,g) ∧
    fe_subset_sat_l(w,b,a) ∧ ∃ A, finite_sat_l(w,A) ∧ ∀ n ∈ b, n ∉ A →
      ∃ x y, entry_sat_l(n,x,f) ∧ entry_sat_l(n,y,g) ∧ edge_sat_l(R,i,j,n,x,y)⟫

set_predicate Extend_d / extend_m (w s D Q R F g) in M using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧ Row_d(w,s,D,Q,i,g) ∧
    ∀ j f, entry_sat_l(j,f,F) → Next_d(w,R,j,i,f,g)⟫
end

variable {q' : Unary M} {r' : Binary M}

def Supports (I : kpair_convention_l.Interpretation M) (w F t : M.Domain) : Prop :=
  ∀ i f a, Entry_d M i f F → M.IsDomainOf I a f → Fe_subset_d I w t a

/-- A lower bound of the domains works for all pair constraints.
This is used both inside the recursion and at its full length. -/
theoremₛ history (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p)
    (rep : Represents M p D Q R q' r') (hs : inf s)
    (ao : ord α) (incl : M.MemberSubset α p) (sq : seq F α)
    (rows : ∀ i f, ent i f F → Row_d pairs w s D Q i f)
    (links : ∀ i j f g, M.mem i j → ent i f F → ent j g F → Next_d pairs w R i j f g) :
    ∃ t, inf t ∧ fe t s ∧ Supports pairs w F t ∧ Traces pairs w D α F t q' r' := by
  obtainₛ P,pow' := ⟪𝒫(w)⟫
  obtainₛ H,fh,read := ⟪i ∈ α ↦ a ∈ P | ∃ f, entry_sat_l(i,f,F) ∧
    Formula.satisfies_isDomain_iff(a,f)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨f,hf⟩ := (sq.2 i).mp hi
    obtain_dep ⟨a,d,_⟩ := rows i f hf
    exact ⟨a,f,hf,d⟩
  case unique =>
    rintro i _ a b ⟨f,hf,d⟩ ⟨g,hg,e⟩
    have eq := sq.1.2 i f g hf hg
    subst g
    exact d.eq Z.1 e
  case bound =>
    rintro i a _ ⟨f,hf,d⟩
    obtain_dep ⟨b,e,hb,_⟩ := rows i f hf
    exact (pow' a).mpr ((e.eq Z.1 d) ▸ hb.1)
  obtain_dep ⟨t,ht,ts,low⟩ := common Z hw po closed ao
    (ZF.exists_inclusionInjection zf pairs incl) hs ⟨fh.1,fh.2.1⟩ (by
      intro i a ia
      obtain_dep ⟨_,f,hf,d⟩ := (read i a).mp ia
      obtain_dep ⟨b,e,hb,bs,_⟩ := rows i f hf
      have eq := e.eq Z.1 d
      subst b
      exact ⟨hb,bs⟩) (by
      intro i j a b ij ia jb
      obtain_dep ⟨_,f,hf,d⟩ := (read i a).mp ia
      obtain_dep ⟨_,g,hg,e⟩ := (read j b).mp jb
      obtain_dep ⟨x,y,xf,yg,yx,_⟩ := links i j f g ij hf hg
      have eq := xf.eq Z.1 d
      have eq' := yg.eq Z.1 e
      subst x y
      exact yx)
  have supports : Supports pairs w F t := fun i f a hf d =>
    low i a ((read i a).mpr ⟨(sq.2 i).mpr ⟨f,hf⟩,f,hf,d⟩)
  have cells i f (hf : ent i f F) : M.IsSetFunction pairs f ∧ ∀ n x, ent n x f → Cell_d M D n x := by
    obtain_dep ⟨_,_,_,_,fn,c,_⟩ := rows i f hf
    exact ⟨fn,c⟩
  refine ⟨t,ht,ts,supports,sq,fun i f hf => (cells i f hf).1,?_,?_,?_⟩
  · rintro i n x ⟨f,hf,nx⟩
    exact (cells i f hf).2 n x nx
  · intro i hi
    obtain_dep ⟨f,hf⟩ := (sq.2 i).mp hi
    obtain_dep ⟨a,d,_,_,_,c,ok⟩ := rows i f hf
    have good : along a (fun n => ∃ x, ent n x f ∧ Node_d M Q i n x) := ok
    apply Along.mono Z (Along.restrict Z hw good (supports i f a hf d))
    rintro n ⟨x,nx,q⟩
    exact ⟨x,⟨f,hf,nx⟩,(rep.unary i n x (incl i hi) (c n x nx)).mp q⟩
  intro i j hj ij
  have hi := ao.transitive j hj i ij
  obtain_dep ⟨f,hf⟩ := (sq.2 i).mp hi
  obtain_dep ⟨g,hg⟩ := (sq.2 j).mp hj
  obtain_dep ⟨_,b,_,d,_,ok⟩ := links i j f g ij hf hg
  have link : along b (fun n => ∃ x y, ent n x f ∧ ent n y g ∧ Edge_d M R i j n x y) := ok
  apply Along.mono Z (Along.restrict Z hw link (supports j g b hg d))
  rintro n ⟨x,y,nx,ny,r⟩
  exact ⟨x,y,⟨f,hf,nx⟩,⟨g,hg,ny⟩,(rep.binary i j n x y (incl i hi) (incl j hj)
    ((cells i f hf).2 n x nx) ((cells j g hg).2 n y ny)).mp r⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
