import Formalizations.UniversalNull.StrictPathSquare

/-! Reusing a strict name over a larger base. For the independent factor
it suffices that the old endpoint already sees strict positivity. -/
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

def Over.follow (p : Over f) (q : Over b) : Over (b.comp f) :=
  ⟨_,(p.property.compose q.property).choose_spec.1⟩

theorem Over.follow_old (p : Over f) (q : Over b) (x : H) :
    ∀ᶠ y in residual (Point M), (p.follow q).val y (b x) = p.val y x :=
  (p.property.compose q.property).choose_spec.2.2 x

def Over.below (p : Over (b.comp f)) (bi : Function.Injective b) : Over f :=
  ⟨_,p.property.restrict bi⟩

theorem PathSquare.keep {h : CompleteLatticeHom M T} (fi : Function.Injective f)
    (bi : Function.Injective b) (p : Over b) (eq : ∀ x, b (f x) = h x) :
    PathSquare f h (CompleteLatticeHom.id _) b := by
  rw [← show b.comp f = h from CompleteLatticeHom.ext eq]
  exact fixed_lower fi bi p

variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    {l : CompleteLatticeHom R M} {r : CompleteLatticeHom R H} {w : CompleteLatticeHom R W}

theorem read_factor (u : Columns l w) (li : Function.Injective l) (p : Over u.left) :
    StrictName (foot w l) (fun x v => p.val x (u.right v)) := by
  refine ⟨fun x => (p.property.charge x).pull u.right.toBoundedLatticeHom,
    fun v => p.property.read _,fun v => ?_⟩
  rw [show foot w l v = project u.left (u.right v) from
    (right_correct l w li u.left u.right u.projL u.projR v).symm]
  exact p.property.support _

theorem move_factor (f : CompleteLatticeHom M H) (e : ∀ x, f (l x) = r x)
    {p : Point M → W → ℝ≥0∞} (hp : StrictName (foot w l) p) :
    StrictName (foot w r) (fun x => p (stonePull f.toBoundedLatticeHom x)) := by
  refine ⟨fun x => hp.charge _,fun v =>
    readable_pull _ _ (Relative.proj_gc f) (hp.read v),fun v => ?_⟩
  have h := (residual_pull f.toBoundedLatticeHom _ (Relative.proj_gc f)).eventually (hp.support v)
  change ∀ᶠ x in residual (Point H), 0 < p (stonePull f.toBoundedLatticeHom x) v ↔
    x (f (l (project w v))) at h
  rw [e] at h
  exact h

theorem enlarge_factor (u : Columns l w) (v : Columns r w)
    (li : Function.Injective l) (ri : Function.Injective r)
    (f : CompleteLatticeHom M H) (e : ∀ x, f (l x) = r x)
    (p : Over u.left) : Nonempty (Over v.left) := by
  obtain ⟨q,hq,_⟩ := v.pushLeft ri (move_factor f e (read_factor u li p))
  exact ⟨⟨q,hq⟩⟩

theorem PathSquare.extend_both (u : Columns l w) (v : Columns r w)
    (fi : Function.Injective f) (e : ∀ x, f (l x) = r x)
    (p : Over f) (q : Over u.right) :
    ∃ z : Over (carry u v f fi e), Coherent v.left u.left p.val z.val ∧
      Nonempty (Over v.right) := by
  obtain ⟨z,hz⟩ := (PathSquare.product u v fi e).lift p
  have eq : (carry u v f fi e).comp u.right = v.right :=
    CompleteLatticeHom.ext (carry_right u v f fi e)
  refine ⟨z,hz,?_⟩
  rw [← eq]
  exact ⟨q.follow z⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
