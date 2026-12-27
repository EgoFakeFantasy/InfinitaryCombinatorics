import Formalizations.CHBracket.DefinableGraphs

/-!
# The two ambient sets of definable predicates and partial graphs
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

namespace Defined
variable {W : World}

def region (P : Val W → Prop) : Z := ZFSet.range fun x : {x // P x} => x.val.val

def predicates (W : World) : Z :=
  ZFSet.range fun p : {P : Val W → Prop // Unary P} => region p.val

def graph (R : Val W → Val W → Prop) : Z :=
  ZFSet.range fun t : {t : Val W × Val W // R t.1 t.2} => (ordered t.val.1 t.val.2).val

def graphs (W : World) : Z :=
  ZFSet.range fun r : {R : Val W → Val W → Prop // Graph R} => graph r.val

theorem region_iff (P : Val W → Prop) (x : Val W) : x.val ∈ region P ↔ P x := by
  rw [region,ZFSet.mem_range]
  exact ⟨fun ⟨y,h⟩ => (Subtype.ext h : y.val = x) ▸ y.property,fun t => ⟨⟨x,t⟩,rfl⟩⟩

theorem link (R : Val W → Val W → Prop) (x y : Val W) :
    Link_d sets (graph R) x.val y.val ↔ R x y := by
  rw [link_iff,graph,ZFSet.mem_range]
  refine ⟨?_,fun t => ⟨⟨(x,y),t⟩,rfl⟩⟩
  rintro ⟨⟨⟨a,b⟩,r⟩,e⟩
  obtain ⟨rfl,rfl⟩ := pair_eq.mp (show ordered a b = ordered x y from Subtype.ext e)
  exact r

theorem nested (R : Val W → Val W → Prop) (x y z : Val W) :
    Nested_d sets (graph R) x.val y.val z.val ↔ R (ordered x y) z :=
  (nested_iff _ _ _ _).trans ((link_iff _ _ _).symm.trans (link R (ordered x y) z))

theorem paired (P : Val W → Prop) (x y : Val W) :
    Link_d sets (region P) x.val y.val ↔ P (ordered x y) :=
  (link_iff _ _ _).trans (region_iff P (ordered x y))

theorem listed {P : Val W → Prop} (p : Unary P) : region P ∈ predicates W :=
  ZFSet.mem_range.mpr ⟨⟨_,p⟩,rfl⟩

theorem included {R : Val W → Val W → Prop} (r : Graph R) : graph R ∈ graphs W :=
  ZFSet.mem_range.mpr ⟨⟨_,r⟩,rfl⟩

theorem pred_iff {A : Z} : A ∈ predicates W ↔ ∃ P : Val W → Prop, Unary P ∧ A = region P := by
  rw [predicates,ZFSet.mem_range]
  exact ⟨fun ⟨p,e⟩ => ⟨_,p.property,e.symm⟩,fun ⟨_,p,e⟩ => ⟨⟨_,p⟩,e.symm⟩⟩

theorem graph_iff {A : Z} : A ∈ graphs W ↔
    ∃ R : Val W → Val W → Prop, Graph R ∧ A = graph R := by
  rw [graphs,ZFSet.mem_range]
  exact ⟨fun ⟨p,e⟩ => ⟨_,p.property,e.symm⟩,fun ⟨_,p,e⟩ => ⟨⟨_,p⟩,e.symm⟩⟩

theorem slots (W : World) : Variables_d sets W.U (graphs W) := by
  refine ⟨⟨_,included Graph.identity,fun x hx => (link _ ⟨x,hx⟩ ⟨x,hx⟩).mpr rfl⟩,
    fun c hc => ⟨_,included (Graph.param ⟨c,hc⟩),fun x hx => (link _ ⟨x,hx⟩ ⟨c,hc⟩).mpr rfl⟩,
    ⟨_,included Graph.head,fun x hx y hy => (nested _ ⟨x,hx⟩ ⟨y,hy⟩ ⟨x,hx⟩).mpr ⟨_,rfl⟩⟩,?_⟩
  intro f hf
  obtain ⟨R,r,rfl⟩ := graph_iff.mp hf
  refine ⟨_,included r.shift,fun x hx y hy z hz m => ?_⟩
  exact (nested _ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩).mpr ⟨_,_,rfl,(link R ⟨y,hy⟩ ⟨z,hz⟩).mp m⟩

theorem atomic (W : World) : Atomic_d sets W.U (graphs W) (predicates W) := by
  intro f hf g hg
  obtain ⟨R,r,rfl⟩ := graph_iff.mp hf
  obtain ⟨S,s,rfl⟩ := graph_iff.mp hg
  let m := fun x y : Val W => x.val ∈ y.val
  let l := fun x y : Val W => x.val ⊆ y.val
  refine ⟨_,listed (r.compare s (P := m) (DefRel.mem 0 1)),
    _,listed (r.compare s (P := Eq) (DefRel.eq 0 1)),
    _,listed (r.compare s (P := l) Graph.subset),?_⟩
  intro x hx y hy z hz t u
  let a : Val W := ⟨_,hx⟩
  have h := r.compared s ((link R a ⟨_,hy⟩).mp t) ((link S a ⟨_,hz⟩).mp u)
  exact ⟨(region_iff _ a).trans (h m),(region_iff _ a).trans ((h Eq).trans Subtype.ext_iff),
    (region_iff _ a).trans ((h l).trans ⟨fun k _ b => k b,fun k _ => k _⟩)⟩

end Defined
end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
