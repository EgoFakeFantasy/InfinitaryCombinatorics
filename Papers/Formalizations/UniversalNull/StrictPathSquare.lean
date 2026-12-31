import Formalizations.UniversalNull.ProductMap
import Formalizations.UniversalNull.SamplerArrow

/-! A path square carries each old strictly positive probability name.
This is a universal property of the entire square, independent of any
designated sampler probabilities. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {M N K L H T : Type u}
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N] [CompleteBooleanAlgebra K]
    [CompleteBooleanAlgebra L] [CompleteBooleanAlgebra H] [CompleteBooleanAlgebra T]
    {f : CompleteLatticeHom M H} {g : CompleteLatticeHom N T} {k : CompleteLatticeHom K L}
    {a : CompleteLatticeHom M N} {b : CompleteLatticeHom H T}
    {c : CompleteLatticeHom N K} {d : CompleteLatticeHom T L}

structure PathSquare (f : CompleteLatticeHom M H) (g : CompleteLatticeHom N T)
    (a : CompleteLatticeHom M N) (b : CompleteLatticeHom H T) : Prop where
  src : Function.Injective f
  tgt : Function.Injective g
  low : Function.Injective a
  high : Function.Injective b
  comm : ∀ t, b (f t) = g (a t)
  correct : ∀ z, project g (b z) = a (project f z)
  lift : ∀ p : Over f, ∃ q : Over g, Coherent b a p.val q.val

theorem PathSquare.ident (fi : Function.Injective f) :
    PathSquare f f (CompleteLatticeHom.id _) (CompleteLatticeHom.id _) :=
  ⟨fi,fi,Function.injective_id,Function.injective_id,fun _ => rfl,fun _ => rfl,
    fun p => ⟨p,fun _ => Eventually.of_forall fun _ => rfl⟩⟩

theorem PathSquare.trans (u : PathSquare f g a b) (v : PathSquare g k c d) :
    PathSquare f k (c.comp a) (d.comp b) := by
  refine ⟨u.src,v.tgt,v.low.comp u.low,v.high.comp u.high,?_,?_,?_⟩
  · intro t
    rw [CompleteLatticeHom.comp_apply,u.comm,v.comm]; rfl
  · intro z
    rw [CompleteLatticeHom.comp_apply,v.correct,u.correct]; rfl
  intro p
  obtain ⟨q,qc⟩ := u.lift p
  obtain ⟨r,rc⟩ := v.lift q
  exact ⟨r,qc.trans rc⟩

theorem PathSquare.over (u : PathSquare f g a b) (p : Over f) : Nonempty (Over g) :=
  ⟨(u.lift p).choose⟩

theorem PathSquare.fixed_lower (fi : Function.Injective f) (bi : Function.Injective b)
    (p : Over b) : PathSquare f (b.comp f) (CompleteLatticeHom.id _) b := by
  refine ⟨fi,bi.comp fi,Function.injective_id,bi,fun _ => rfl,?_,?_⟩
  · intro z
    rw [project_comp,project_map _ bi]; rfl
  intro q
  obtain ⟨r,hr,_,old⟩ := q.property.compose p.property
  exact ⟨⟨r,hr⟩,old⟩

theorem PathSquare.enlarge (u : PathSquare f g a b) (di : Function.Injective d)
    (p : Over d) : PathSquare f (d.comp g) a (d.comp b) :=
  u.trans (PathSquare.fixed_lower u.tgt di p)

theorem PathSquare.shrink {j : CompleteLatticeHom L T} {g' : CompleteLatticeHom N L}
    {b' : CompleteLatticeHom H L} (u : PathSquare f g a b)
    (ji : Function.Injective j) (eg : j.comp g' = g) (eb : j.comp b' = b) :
    PathSquare f g' a b' := by
  subst g b
  refine ⟨u.src,fun _ _ e => u.tgt (congrArg j e),u.low,
    fun _ _ e => u.high (congrArg j e),fun t => ji (u.comm t),?_,?_⟩
  · intro z
    have e := u.correct z
    rwa [CompleteLatticeHom.comp_apply,project_comp,project_map _ ji] at e
  intro p
  obtain ⟨q,hq⟩ := u.lift p
  exact ⟨⟨_,q.property.restrict ji⟩,hq⟩

theorem PathSquare.random {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fi : Function.Injective f) :
    PathSquare f (rebase μ f) (extend μ M) (extend μ H) := by
  refine ⟨fi,rebase_inj _ _ fi,extend_inj _,extend_inj _,fun _ => rfl,
    rebase_project μ f,?_⟩
  intro p
  obtain ⟨q,hq,old⟩ := rebase_state μ f p.property
  exact ⟨⟨q,hq⟩,old⟩

variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    {l : CompleteLatticeHom R M} {r : CompleteLatticeHom R H} {w : CompleteLatticeHom R W}

theorem PathSquare.product (u : Columns l w) (v : Columns r w)
    (fi : Function.Injective f) (e : ∀ x, f (l x) = r x) :
    PathSquare f (carry u v f fi e) u.left v.left :=
  ⟨fi,carry_inj u v f fi e,u.injL,v.injL,fun x => (carry_left u v f fi e x).symm,
    carry_project u v f fi e,carry_strict u v f fi e⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
