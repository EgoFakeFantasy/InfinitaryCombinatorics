import Formalizations.UniversalNull.StateCoherence
import Formalizations.UniversalNull.CommonPath
import Formalizations.UniversalNull.NameLimit
import Formalizations.UniversalNull.FamilyOrbit
import Formalizations.UniversalNull.FixedRandomColumn

/-! A single extension over the common factor W. In the target only
commutation and rectangle compatibility are required. In particular
the target may append a full input after forming the relative product. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

open Relative

variable {D A M N W : Type u} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N] [CompleteBooleanAlgebra W]
    {f : CompleteLatticeHom D A} {g : CompleteLatticeHom D W} (c : Columns f g)
    (k : CompleteLatticeHom D M) (j : CompleteLatticeHom M N) (l : CompleteLatticeHom W N)
    {r : A → M} {p : Point M → A → ℝ≥0∞}
    {s : ProductBA f g → N} {q : Point N → ProductBA f g → ℝ≥0∞}

theorem compatible_rectangle (a : A) (t : W) :
    c.left a ⊓ c.right t = ⊥ ↔ a ⊓ f (project g t) = ⊥ := by
  rw [inf_comm,← project_inf_eq_bot c.right,left_correct f g c.left c.right c.projL c.projR]
  exact foot_zero f g a t

open Classical in
def ExtendsProduct (p : Point M → A → ℝ≥0∞) (q : Point N → ProductBA f g → ℝ≥0∞) :=
  ∀ a t, ∀ᶠ x in residual (Point N),
    q x (c.left a ⊓ c.right t) = if x (l t) then p (stonePull j.toBoundedLatticeHom x) a else 0

theorem product_state (hp : StrictName r p)
    (comm : ∀ d, j (k d) = l (g d))
    (pin : ∀ d, ∀ᶠ x in residual (Point M), x (k d) → p x (f d) = 1) :
    ∃ s q, StrictName s q ∧ Coherent c.left j p q ∧ ExtendsProduct c j l p q := by
  let u := stonePull j.toBoundedLatticeHom
  let v := stonePull l.toBoundedLatticeHom
  have read (t : W) : ∃ S : Set (Point N), MeasurableSet S ∧
      ∀ᶠ x in residual (Point N), v x t ↔ x ∈ S :=
    ⟨_,(trace_open (l t)).measurableSet,Eventually.of_forall fun _ => Iff.rfl⟩
  have same (d : D) : ∀ᶠ x in residual (Point N), v x (g d) → p (u x) (f d) = 1 := by
    filter_upwards [(residual_pull j.toBoundedLatticeHom _ (Relative.proj_gc j)).eventually
      (pin d)] with x h
    change x (l (g d)) → _
    rw [← comm]
    exact h
  obtain ⟨q,hq,rq,old,cut⟩ := aligned_product (fun x => p (u x)) (fun _ => hp.charge _)
    (fun a => readable_pull j.toBoundedLatticeHom _ (Relative.proj_gc j) (hp.read a))
    c.left.toBoundedLatticeHom c.right.toBoundedLatticeHom v read
    f.toBoundedLatticeHom g.toBoundedLatticeHom (project g) (Relative.proj_gc g)
    (fun a t => (compatible_rectangle c a t).mp) same
  obtain ⟨s,hs⟩ := support_name q hq rq
  exact ⟨s,q,hs,old,cut⟩

theorem product_support (hp : StrictName r p) (hq : StrictName s q)
    (ext : ExtendsProduct c j l p q) (a : A) (t : W) :
    s (c.left a ⊓ c.right t) = j (r a) ⊓ l t := by
  classical
  have eq : ∀ᶠ x in residual (Point N), x (s (c.left a ⊓ c.right t)) ↔ x (j (r a) ⊓ l t) := by
    filter_upwards [hq.support (c.left a ⊓ c.right t),ext a t,(residual_pull j.toBoundedLatticeHom _
      (Relative.proj_gc j)).eventually (hp.support a)] with x hx e he
    rw [← hx,e,InfHomClass.map_inf]
    change _ ↔ x (j (r a)) ∧ x (l t)
    change 0 < p (stonePull j.toBoundedLatticeHom x) a ↔ x (j (r a)) at he
    by_cases h : x (l t) <;> simp [h,he]
  exact le_antisymm ((trace_residual_le _ _).mp (eq.mono fun _ h => h.mp))
    ((trace_residual_le _ _).mp (eq.mono fun _ h => h.mpr))

theorem narrow_rectangle (v : ProductBA f g) (nv : v ≠ ⊥) :
    ∃ a t, a ≠ ⊥ ∧ a ≤ f (project g t) ∧ c.left a ⊓ c.right t ≤ v := by
  obtain ⟨a,t,n,h⟩ := c.dense v nv
  exact ⟨a ⊓ f (project g t),t,fun z => n ((compatible_rectangle c _ _).mpr z),inf_le_right,
    (inf_le_inf (OrderHomClass.mono c.left inf_le_left) le_rfl).trans h⟩

theorem product_positive (hp : StrictName r p) (hq : StrictName s q)
    (ext : ExtendsProduct c j l p q)
    (rect : ∀ b t, j b ⊓ l t = ⊥ ↔ b ⊓ k (project g t) = ⊥)
    (pin : ∀ d, ∀ᶠ x in residual (Point M), x (k d) → p x (f d) = 1)
    {a : A} {t : W} (le : a ≤ f (project g t)) (hit : r a ≠ ⊥) :
    s (c.left a ⊓ c.right t) ≠ ⊥ := by
  rw [product_support c j l hp hq ext,Ne,rect]
  have bound : r a ≤ k (project g t) := (StrictName.upper k f hp pin a).trans
    (OrderHomClass.mono k ((project_le f).mpr le))
  rwa [inf_eq_left.mpr bound]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
