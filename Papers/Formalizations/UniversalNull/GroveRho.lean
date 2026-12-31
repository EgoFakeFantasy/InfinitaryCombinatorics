import Formalizations.UniversalNull.GroveMass
import Formalizations.UniversalNull.BorelMasks
import Formalizations.UniversalNull.TupleIdentity

/-! The table identity over an arbitrary prefix, with arbitrary
joint events and all Borel masks on the remaining positions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

open Birth
variable {F : Type} [Fintype F] {ν : Measure Input} {c : F → Cell}
    (s : Installed (Point T) ν c)

variable {I J : Type} [Fintype I] [Fintype J]

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

open MassOp
variable (d : I ↪ F) (p : FibreRow R T I) (q : FibreRow R T J)

variable {θ : BoundedLatticeHom (GroveBA f) (pinnedGrove f F)}
    (hθ : Arranges f hi s θ) (D : NameIntegral (booleanState θ))

set_option maxHeartbeats 1000000 in
include hθ in
theorem grove_forward_rows (u : J → Cell) :
    D.massOp.run (massAt ((pinLaw b (c ∘ d)).prod (inputs b a J)) (univ ×ˢ rectangle u)
      (pinImage b a hb ha (c ∘ d) J s.d _
        (groveJ f hi b a hb ha _ ((p.concat q).val f)))) =
    massAt (inputs b a J) (rectangle u) (groveRead f hi b a hb ha F J
      (tupleMap f (d.sumMap (Function.Embedding.refl J)) ((p.concat q).val f))) := by
  obtain ⟨P⟩ := reading_exists (readBack (catIso (Grove f)))
  refine paired_values f hi (p.concat q).slot (D.cont _) (integrate_cont _ _ _ _) ?_
  intro x z e h w l r
  obtain ⟨K,hK,use⟩ := pin_keys b a (c ∘ d) s.d u
  obtain ⟨L,hL,m⟩ := row_keys u
  have a₁ : AtCat (arranged f s x z e) (stonePull θ w) := Arranges.specialize f hi s hθ x z e w l r
  have a₂ := AtCat.evaluate_row f P (p.concat q) _ _ _ hK use _
    (arranged_resolved f s x z e h) a₁
  have a₃ := AtCat.evaluate_row f P q (inputs b a J) (rectangle u) id hL
    (Eventually.of_forall m) x (fun j => h (.inr j)) l
  have eq := AtCat.pinned f d p r
  rw [eval_mass,grove_pin_read f hi s b a hb ha d p q P (rectangle_meas u),
    grove_mount_read f hi b a hb ha d p q P (rectangle_meas u)]
  let A := (groveCol f hi F).right (tupleMap f d (p.val f))
  let G := (groveCol f hi F).left.toBoundedLatticeHom
  refine a₂.trans ?_
  rw [arranged_mass]
  change _ = (traceSet A).indicator
    (fun v => P.value (rowMeasure f q (inputs b a J) (rectangle u) id) (stonePull G v)) w
  by_cases yes : w ∈ traceSet A
  · rw [indicator_of_mem yes]
    have ok := eq.mp yes
    simpa only [rowMeasure,ok,true_and,id_eq] using a₃.symm
  rw [indicator_of_notMem yes]
  have no := mt eq.mpr yes
  simp [no]

include hθ in
theorem grove_rho {H : Set (J → Input)} (mH : MeasurableSet H)
    (x : TupleBA f (I ⊕ J)) :
    D.massOp.run (massAt ((pinLaw b (c ∘ d)).prod (inputs b a J)) (univ ×ˢ H)
      (pinImage b a hb ha (c ∘ d) J s.d _ (groveJ f hi b a hb ha _ x))) =
    massAt (inputs b a J) H (groveRead f hi b a hb ha F J
      (tupleMap f (d.sumMap (Function.Embedding.refl J)) x)) := by
  refine all_masks D _ _ (fun u => ?_) mH
  exact tuple_identity f D
    ((pinImage b a hb ha (c ∘ d) J s.d _).comp
      (groveJ f hi b a hb ha (I ⊕ J))).toBoundedLatticeHom
    ((groveRead f hi b a hb ha F J).comp (tupleMap f (d.sumMap (Function.Embedding.refl J))))
    (univ ×ˢ rectangle u) (rectangle_meas u)
    (fun p q => grove_forward_rows f hi s b a hb ha d p q hθ D u) x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
