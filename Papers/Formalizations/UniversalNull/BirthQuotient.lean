import Formalizations.UniversalNull.StoneMixture
import Formalizations.UniversalNull.BirthReverse
import Formalizations.UniversalNull.RelativeStrict

/-! Strict state on the quotient over the random-input side, for the
actual completed amalgam constructed from the forest and the old product. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal
universe u

variable {Z T : Type u} [TopologicalSpace Z] [Nonempty Z] [CompleteBooleanAlgebra T]

def pairCoord (p : Pair Z T) : Relative.Positive T := ⟨p.val.2,p.property.2.2⟩

theorem pair_projection (Z T : Type u) [TopologicalSpace Z] [Nonempty Z]
    [CompleteBooleanAlgebra T] : IsProjection (pairCoord (Z := Z) (T := T)) where
  mono := fun _ _ h => h.2
  dense t := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    exact ⟨⟨(univ,t.val),isOpen_univ,⟨⟨fun _ => z⟩,trivial⟩,t.property⟩,le_rfl⟩
  lift p t h := ⟨⟨(p.val.1,t.val),p.property.1,p.property.2.1,t.property⟩,
    ⟨le_rfl,h⟩,le_rfl⟩

theorem pair_column (Z T : Type u) [TopologicalSpace Z] [Nonempty Z] [CompleteBooleanAlgebra T] :
    ∃ f : CompleteLatticeHom T (Algebra Z T), Function.Injective f ∧ project f = projection := by
  obtain ⟨f,inj,pr⟩ := Relative.embed_positive _ (pair_projection Z T)
  refine ⟨f,inj,funext fun x => le_antisymm ((project_le f).mpr ?_) ?_⟩
  · apply (cone_span _).2
    rintro _ ⟨le,p,rfl⟩
    rw [← project_le,pr]
    exact le_iSup₂_of_le p le le_rfl
  apply iSup₂_le
  intro p le
  exact (pr p).ge.trans ((Relative.proj_gc f).monotone_l le)

variable {P : Type u} [Preorder P] [Nonempty P] {ι : Type} [Fintype ι]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

open Classical in
theorem reverse_quotient :
    ∃ e : Completion (Step (SpaceOf P) (inputs b a ι)) ≃o Full b a (SpaceOf P) ι,
    ∃ j : CompleteLatticeHom (Completion (ι → P)) (Completion (Step (SpaceOf P) (inputs b a ι))),
      Function.Injective j ∧
      (∀ p, e (cone p) = p.value) ∧
      (∀ t, e (j (cone t)) = sampleVal b a (conditionRows t).val) ∧
      (∀ x, x ∈ range j ↔ fixedEvent b a hb ha (e x)) ∧
    ∃ f : CompleteLatticeHom (Completion (ι → P)) (Algebra (SpaceOf P) (Completion (ι → P))),
      Function.Injective f ∧ project f = projection ∧
    ∃ c : Relative.Columns f j, ∃ q, StrictName (project c.right) q := by
  let := sectionBA (Z := SpaceOf P) (inputs b a ι) (rectangle_pos b a hb ha)
  obtain ⟨e,j,_,inj,_,val,samp,fix,_⟩ := forest_column (P := P) (ι := ι) b a hb ha
  obtain ⟨f,fi,pr⟩ := pair_column (SpaceOf P) (Completion (ι → P))
  obtain ⟨c⟩ := Relative.columns f j fi inj
  refine ⟨e,j,inj,val,samp,fix,f,fi,pr,c,?_⟩
  let k := e.toCompleteLatticeHom.comp j
  obtain ⟨s,α,_,_,support⟩ := birth_support (rectangle_pos b a hb ha) k
  let F : Move → BoundedLatticeHom (Algebra (SpaceOf P) (Completion (ι → P)))
      (Completion (Step (SpaceOf P) (inputs b a ι))) :=
    fun g => e.symm.toCompleteLatticeHom.toBoundedLatticeHom.comp (s.comp (.ofClass (α g)))
  have join (x) : (⨆ g, F g x) = Relative.foot f j x := by
    apply e.injective
    rw [OrderIso.map_iSup,Relative.foot,pr]
    exact (iSup_congr fun g => e.apply_symm_apply (s (α g x))).trans (support x)
  obtain ⟨p,hp⟩ := strict_family F _ join
  obtain ⟨q,hq,_,_⟩ := c.pushRight hp
  exact ⟨q,hq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
