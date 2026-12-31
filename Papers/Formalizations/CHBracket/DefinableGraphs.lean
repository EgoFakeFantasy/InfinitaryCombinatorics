import Formalizations.CHBracket.FiniteBase
import Formalizations.CHBracket.DefConnectives

/-!
# Definable partial graphs for interpreting variables

No global choice function in the model is needed. The first projection
is a partial graph on ordered pairs. A shifted graph reads the second
coordinate of a pair and applies the original graph to it.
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
variable {W : World} {n : ℕ}

def ordered (x y : Val W) : Val W := ⟨_,W.pair x.property y.property⟩

theorem pair_eq {x y u v : Val W} : ordered x y = ordered u v ↔ x = u ∧ y = v := by
  rw [Subtype.ext_iff]
  exact ZFSet.pair_inj.trans (and_congr Subtype.val_inj Subtype.val_inj)

theorem pair (i j k : Fin n) : DefRel W (fun ρ => ρ i = ordered (ρ j) (ρ k)) :=
  ⟨3,.pair 0 1 2,![.inl i,.inl j,.inl k],fun ρ =>
    (show (ρ i).val = (ordered (ρ j) (ρ k)).val ↔ ρ i = ordered (ρ j) (ρ k) from
      Subtype.val_inj)⟩

abbrev Unary (P : Val W → Prop) := DefRel W (fun ρ : Vars W 1 => P (ρ 0))

structure Graph (R : Val W → Val W → Prop) : Prop where
  test : DefRel W (fun ρ : Vars W 2 => R (ρ 0) (ρ 1))
  unique : ∀ x y z, R x y → R x z → y = z

theorem unary_pair {P : Val W → Prop} (h : Unary P) :
    DefRel W (fun ρ : Vars W 2 => P (ordered (ρ 0) (ρ 1))) := by
  have f : DefFun W (fun ρ : Vars W 2 => ordered (ρ 0) (ρ 1)) := pair 0 1 2
  exact f.apply (h.pull (fun _ => 0))

theorem project {P : Val W → Prop} (h : Unary P) :
    Unary (fun x => ∃ y, P (ordered y x)) :=
  (unary_pair h).existsE

namespace Graph
variable {R S : Val W → Val W → Prop}

theorem identity : Graph (fun x y : Val W => y = x) :=
  ⟨DefRel.eq 1 0,fun _ _ _ h k => h.trans k.symm⟩

theorem param (c : Val W) : Graph (fun _ y : Val W => y = c) :=
  ⟨DefRel.constEq 1 c,fun _ _ _ h k => h.trans k.symm⟩

theorem head : Graph (fun x y : Val W => ∃ z, x = ordered y z) := by
  refine ⟨(pair (n := 3) 1 2 0).existsE,?_⟩
  rintro _ y z ⟨a,rfl⟩ ⟨b,h⟩
  exact (pair_eq.mp h).1

theorem shift (r : Graph R) :
    Graph (fun x y => ∃ u v, x = ordered u v ∧ R v y) := by
  refine ⟨((pair (n := 4) 2 1 0).both (r.test.pull ![0,3])).existsE.existsE,?_⟩
  rintro _ y z ⟨u,v,rfl,p⟩ ⟨s,t,e,q⟩
  obtain ⟨rfl,rfl⟩ := pair_eq.mp e
  exact r.unique _ _ _ p q

def compose (R S : Val W → Val W → Prop) (P : Val W → Val W → Prop) (x : Val W) :=
  ∃ y z, R x y ∧ S x z ∧ P y z

theorem compare (r : Graph R) (s : Graph S) {P : Val W → Val W → Prop}
    (p : DefRel W (fun ρ : Vars W 2 => P (ρ 0) (ρ 1))) :
    Unary (compose R S P) :=
  ((r.test.pull ![2,1]).both
    ((s.test.pull ![2,0]).both (p.pull ![1,0]))).existsE.existsE

theorem compared (r : Graph R) (s : Graph S) {x y z : Val W} (a : R x y) (b : S x z)
    (P : Val W → Val W → Prop) : compose R S P x ↔ P y z := by
  refine ⟨?_,fun t => ⟨y,z,a,b,t⟩⟩
  rintro ⟨c,d,h,k,m⟩
  rwa [r.unique _ _ _ a h,s.unique _ _ _ b k]

theorem subset : DefRel W (fun ρ : Vars W 2 => (ρ 0).val ⊆ (ρ 1).val) := by
  apply ((DefFun.var (W := W) (n := 2) 0).subset (DefFun.var 1)).congr
  exact fun ρ => ⟨fun p _ t => p ⟨_,World.down (ρ 0).property t⟩ t,fun s _ t => s t⟩

end Graph
end Defined
end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
