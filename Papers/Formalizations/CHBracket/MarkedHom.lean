import Formalizations.CHBracket.MarkedColumns

/-!
# A single ground homomorphism respecting every cut

The graph runs from the full target algebra to the full source
algebra. Preservation of the initial subalgebras gives all the
coherent restrictions, with no requirement of preserving infinite joins.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}

structure Hom {P Q : System S J} (m : Marking P Q) where
  dom : S.Domain
  ran : S.Domain
  graph : S.Domain
  input : Q.Algebra dom
  output : P.Algebra ran
  fn : Fn0_d dom ran graph
  top : Rd_entry_d Q.B P.B graph
  neg : ∀ {U V X Y}, Rd_entry_d U X graph → Rd_entry_d V Y graph → Q.Neg U V → P.Neg X Y
  meet : ∀ {U V W X Y Z}, Rd_entry_d U X graph → Rd_entry_d V Y graph → Rd_entry_d W Z graph →
    Inter_d (S := S) U V W → Inter_d (S := S) X Y Z
  early : ∀ {i U V}, S.mem i J → Rd_entry_d U V graph → Q.Early i U → P.Early i V
  marked : ∀ {d p U V}, m.Maps d p → Rd_entry_d U V graph → S.mem p U → S.mem d V
  initial : ∀ {i d p U V}, S.mem i J → m.Identifies i → m.Maps d p →
    Rd_entry_d U V graph → Q.Early i U → (S.mem d V ↔ S.mem p U)

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W X Y : S.Domain}

abbrev Maps (U V) := Rd_entry_d U V π.graph

theorem domain (t : π.Maps U V) : Q.Open U := (π.input U).mp (π.fn.bound_l t).1
theorem range (t : π.Maps U V) : P.Open V := (π.output V).mp (π.fn.bound_l t).2
theorem total (u : Q.Open U) : ∃ V, π.Maps U V := by
  obtain ⟨V,_,t⟩ := π.fn.2.1 U ((π.input _).mpr u)
  exact ⟨V,t⟩
theorem unique (a : π.Maps U V) (b : π.Maps U W) : V = W :=
  π.fn.2.2 _ (π.fn.bound_l a).1 _ (π.fn.bound_l a).2 _ (π.fn.bound_l b).2 a b

theorem mono (a : π.Maps U V) (b : π.Maps X Y) (s : S.MemberSubset U X) :
    S.MemberSubset V Y :=
  fun p t => ((π.meet a b a (fun x => ⟨fun h => ⟨h,s x h⟩,And.left⟩) p).mp t).2

theorem bottom {E} (e : ∀ x, ¬ S.mem x E) : π.Maps E E := by
  have n : Q.Neg Q.B E := fun p =>
    ⟨fun h => (e _ h).elim,fun h => (h.2 _ h.1 (Q.refl h.1) h.1).elim⟩
  obtain ⟨X,t⟩ := π.total (Q.neg_open Q.top n)
  have h := π.neg π.top t n
  have g : P.Neg P.B E := fun p =>
    ⟨fun u => (e _ u).elim,fun u => (u.2 _ u.1 (P.refl u.1) u.1).elim⟩
  exact P.neg_unique h g ▸ t

end Hom

namespace Marking
variable {P Q : System S J} (m : Marking P Q)

theorem hom (o : ∀ i, S.mem i J → S.IsOrdinal i) (k : S.mem j J)
    (last : ∀ i, S.mem i J → i = j ∨ S.mem i j) (allQ : ∀ p, Q.Has p → Q.Level j p) :
    Nonempty (Hom m) := by
  obtain ⟨E,t,h⟩ := m.history o
  obtain ⟨F,r⟩ := h j k
  have f := m.full t k r
  obtain ⟨A,a⟩ := Q.algebra
  obtain ⟨B,b⟩ := P.algebra
  obtain ⟨G,g,l⟩ := m.columns k f allQ a b
  have read {i U V} (s : S.mem i J) (u : Rd_entry_d U V G) (e : Q.Early i U) :
      ∃ D, m.MaximalAt i D ∧ Column_d (S := S) P.B D U V := by
    obtain ⟨y,z⟩ := (l _ _).mp u
    rcases last i s with eq|ij
    · subst i
      exact ⟨F,f,z⟩
    obtain ⟨D,d⟩ := h i s
    have c := m.full t s d
    exact ⟨D,c,m.column_agreement s c f.1 (m.earlier t s k ij d r) y e z⟩
  refine ⟨⟨A,B,G,a,b,g,(l _ _).mpr ⟨Q.top,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · exact fun d => ⟨fun y => ⟨y,m.all f.1 y⟩,And.left⟩
  · intro U V X Y x y n
    obtain ⟨u,c⟩ := (l _ _).mp x
    exact m.column_neg k f u (Q.last_early allQ u) n c ((l _ _).mp y).2
  · intro U V W X Y Z x y z p
    obtain ⟨u,c⟩ := (l _ _).mp x
    obtain ⟨v,d⟩ := (l _ _).mp y
    exact m.column_meet k f u (Q.last_early allQ u) v (Q.last_early allQ v)
      p c d ((l _ _).mp z).2
  · intro i U V s x e
    obtain ⟨D,d,c⟩ := read s x e
    exact (m.column_open s d ((l _ _).mp x).1 e c).2
  · intro d p U V x y v
    obtain ⟨u,c⟩ := (l _ _).mp y
    exact (c _).mpr ⟨m.domain x,m.marked k f x u (Q.last_early allQ u) v⟩
  intro i d p U V s id x y e
  obtain ⟨D,w,c⟩ := read s y e
  exact (c d).trans ((and_iff_right (m.domain x)).trans
    (m.initial_all s w id x ((l _ _).mp y).1 e))

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
