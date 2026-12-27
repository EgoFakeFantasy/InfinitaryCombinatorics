import Formalizations.CHBracket.EmbeddingFilter

/-!
# Internal completeness and normality of the derived measure

For a short sequence, all indices of its image are fixed. For the
diagonal intersection the indices below the seed are exactly the
fixed indices. Both arguments use the internal sequence graph.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Embeddings
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B a b c d e g h i j k m n p q r s t x y z : S.Domain}

namespace Arrow
variable (W : Arrow (S := S) κ)

theorem lookup (f : W.X.Domain) (seq : Sequence_d S A f.val)
    {i : W.Y.Domain} (hi : S.mem i.val κ) (u : S.mem i.val A) :
    ∃ x : W.X.Domain, Link_d S f.val i.val x.val ∧ Link_d W.Y (W.j f) i (W.j x) ∧
      ∀ y, Link_d W.Y (W.j f) i y → W.j x = y := by
  obtain ⟨a,h,t⟩ := seq.2 _ u
  let x : W.X.Domain := ⟨a,output W.tr f.property h⟩
  have sole : Sole_d W.X f (W.small hi) x := by
    intro y e
    exact Subtype.ext (t _ ((W.entry _ _ _).mp e))
  have link := W.map_entry f (W.small hi) x ((W.entry _ _ _).mpr h)
  have b := (W.sole _ _ _).mp sole
  have eq : W.j (W.small hi) = i := Subtype.ext (W.fixed hi)
  rw [eq] at b link
  exact ⟨x,h,link,b⟩

theorem seed_in (d : W.Derived D) (f : W.X.Domain) (seq : Sequence_d S A f.val)
    (into : Into_d S A f.val D) {i : W.Y.Domain} (hi : S.mem i.val κ) (u : S.mem i.val A)
    (y : W.Y.Domain) (h : Link_d W.Y (W.j f) i y) : W.Y.mem W.seed y := by
  obtain ⟨x,t,_,b⟩ := W.lookup f seq hi u
  rw [← b _ h]
  exact ((W.large d x).mp (into _ u _ t)).2

theorem tests (x a f : W.X.Domain) :
    (∀ i, W.X.mem i a → ∀ y, Link_d W.X f i y → W.X.mem x y) ↔
    (∀ i, S.mem i a.val → ∀ y, Link_d S f.val i y → S.mem x.val y) := by
  constructor
  · intro h i u y v
    let j : W.X.Domain := ⟨i,W.tr _ a.property _ u⟩
    let b : W.X.Domain := ⟨y,output W.tr f.property v⟩
    exact h j u b ((W.entry _ _ _).mpr v)
  exact fun h i u y v => h i.val u y.val ((W.entry _ _ _).mp v)

theorem complete (ord : S.IsOrdinal κ) (d : W.Derived D) : Completeness_d S κ W.U D := by
  intro a u r v seq into
  let i := W.small u
  let f : W.X.Domain := ⟨r,v⟩
  let k := W.K
  have base := W.kp
  have sep : Sep_schema_d W.X := separation W.theory
  obtainₛ c, h := ⟪x ∈ k | ∀ t ∈ i, ∀ y, link_sat_l(f,t,y) → x ∈ y⟫ via sep
  have m : W.Y.mem W.seed (W.j c) := by
    refine ((W.meet k i f c).mp h W.seed).mpr ⟨W.critical,fun j p => ?_⟩
    have ja : S.mem j.val a := by
      change S.mem j.val (W.j (W.small u)).val at p
      rwa [W.fixed u] at p
    exact W.seed_in d f seq into (ord.transitive _ u _ ja) ja
  refine ⟨c.val,(W.large d c).mpr ⟨fun _ l => ((h _).mp l).1,m⟩,fun x => ⟨?_,?_⟩⟩
  · intro e
    let y : W.X.Domain := ⟨x,W.tr _ c.property _ e⟩
    have g := (h y).mp e
    exact ⟨g.1,(W.tests y i f).mp g.2⟩
  intro g
  exact (h (W.small g.1)).mpr ⟨g.1,(W.tests (W.small g.1) i f).mpr g.2⟩

theorem normal (d : W.Derived D) : Normal_d S κ W.U D := by
  intro r v seq into
  let f : W.X.Domain := ⟨r,v⟩
  let k := W.K
  have base := W.kp
  have sep : Sep_schema_d W.X := separation W.theory
  obtainₛ c, h := ⟪x ∈ k | ∀ t ∈ x, ∀ y, link_sat_l(f,t,y) → x ∈ y⟫ via sep
  have m : W.Y.mem W.seed (W.j c) :=
    ((W.diagonal k f c).mp h W.seed).mpr
      ⟨W.critical,fun _ p => W.seed_in d f seq into p p⟩
  refine ⟨c.val,(W.large d c).mpr ⟨fun _ l => ((h _).mp l).1,m⟩,fun x => ⟨?_,?_⟩⟩
  · intro e
    let y : W.X.Domain := ⟨x,W.tr _ c.property _ e⟩
    have g := (h y).mp e
    exact ⟨g.1,(W.tests y y f).mp g.2⟩
  intro g
  exact (h (W.small g.1)).mpr ⟨g.1,(W.tests (W.small g.1) (W.small g.1) f).mpr g.2⟩

end Arrow

end Embeddings
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
