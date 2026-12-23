import Formalizations.UniversalNull.SamplerData
import Formalizations.UniversalNull.StateCoherence

/-! Specified maps, including the prescribed finite-position quotient
names. Composition preserves all joint events and all four families of
probability names. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
variable {S : SamplerFrame b a hb ha Y A U}
variable {Y' : Type u} [CompleteBooleanAlgebra Y']
    {A' U' : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A' F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U' F)]
    {S' : SamplerFrame b a hb ha Y' A' U'}
variable {Y'' : Type u} [CompleteBooleanAlgebra Y'']
    {A'' U'' : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A'' F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U'' F)]
    {S'' : SamplerFrame b a hb ha Y'' A'' U''}

variable {D : SamplerData S} {D' : SamplerData S'} {D'' : SamplerData S''}


structure FrameArrow (S : SamplerFrame b a hb ha Y A U)
    (S' : SamplerFrame b a hb ha Y' A' U') where
  y : CompleteLatticeHom Y Y'
  pos : ∀ F [PinSet F], CompleteLatticeHom (A F) (A' F)
  u : ∀ I [PinSet I], CompleteLatticeHom (U I) (U' I)
  base_inj : Function.Injective y
  pos_inj : ∀ F [PinSet F], Function.Injective (pos F)
  base_act : ∀ g z, y (S.baseAct.map g z) = S'.baseAct.map g (y z)
  pos_act : ∀ F [PinSet F] g z, pos F ((S.act F).map g z) = (S'.act F).map g (pos F z)
  ground : ∀ F [PinSet F] z, pos F (S.ground F z) = S'.ground F (y z)
  position : ∀ {F G} [PinSet F] [PinSet G] (f : F ↪ G) z,
    pos G (S.position f z) = S'.position f (pos F z)
  pin : ∀ F [PinSet F] z, pos F (S.pinned F z) = S'.pinned F (u F z)
  sampling : ∀ I [PinSet I] z, rebase _ y (S.sample I z) = S'.sample I (u I z)
  reading : ∀ F J [PinSet F] [PinSet J] z,
    rebase _ (pos F) (S.read F J z) = S'.read F J (u (F ⊕ J) z)

variable (k : FrameArrow S S') (l : FrameArrow S' S'')

theorem FrameArrow.u_inj (I : Type) [PinSet I] : Function.Injective (k.u I) := by
  intro x y e
  apply S.pinned_inj I
  apply k.pos_inj I
  rw [k.pin,k.pin,e]

theorem FrameArrow.row [PinSet I] [PinSet J] (f : I ↪ J) (z : U I) :
    k.u J (S.row f z) = S'.row f (k.u I z) := by
  apply S'.pinned_inj J
  rw [← k.pin,← S.pos_pin,k.position,k.pin,S'.pos_pin]

def FrameArrow.ident (S : SamplerFrame b a hb ha Y A U) : FrameArrow S S where
  y := CompleteLatticeHom.id Y
  pos F _ := CompleteLatticeHom.id (A F)
  u I _ := CompleteLatticeHom.id (U I)
  base_inj := Function.injective_id
  pos_inj _ _ := Function.injective_id
  base_act _ _ := rfl
  pos_act _ _ _ _ := rfl
  ground _ _ _ := rfl
  position _ _ := rfl
  pin _ _ _ := rfl
  sampling _ _ z := rebase_id _ _
  reading _ _ _ _ z := rebase_id _ _

def FrameArrow.thenMap : FrameArrow S S'' where
  y := l.y.comp k.y
  pos F _ := (l.pos F).comp (k.pos F)
  u I _ := (l.u I).comp (k.u I)
  base_inj := l.base_inj.comp k.base_inj
  pos_inj F _ := (l.pos_inj F).comp (k.pos_inj F)
  base_act g z := (congrArg l.y (k.base_act g z)).trans (l.base_act _ _)
  pos_act F _ g z := (congrArg (l.pos F) (k.pos_act F g z)).trans (l.pos_act F g _)
  ground F _ z := (congrArg (l.pos F) (k.ground F z)).trans (l.ground F _)
  position f z := (congrArg (l.pos _) (k.position f z)).trans (l.position f _)
  pin F _ z := (congrArg (l.pos F) (k.pin F z)).trans (l.pin F _)
  sampling I _ z := by rw [← rebase_comp,k.sampling,l.sampling]; rfl
  reading F J _ _ z := by rw [← rebase_comp,k.reading,l.reading]; rfl

structure FrameArrow.Preserves (k : FrameArrow S S') (D : SamplerData S)
    (D' : SamplerData S') : Prop where
  ground : ∀ F [PinSet F], Coherent (k.pos F) k.y (D.groundProb F).val (D'.groundProb F).val
  position : ∀ {F G} [PinSet F] [PinSet G] (f : F ↪ G),
    Coherent (k.pos G) (k.pos F) (D.posProb f).val (D'.posProb f).val
  shift : D.shift = D'.shift
  forward : ∀ C : Table, Coherent k.y (k.pos (Fin C.n)) (D.forward C).val (D'.forward C).val
  reverse : Coherent (k.pos Unit) (rebase (inputs b a Unit) k.y) D.reverse.val D'.reverse.val

theorem Coherent.trans {X Y Z L M N : Type u}
    [CompleteBooleanAlgebra X] [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra Z]
    [CompleteBooleanAlgebra L] [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    {i : CompleteLatticeHom X Y} {j : CompleteLatticeHom L M}
    {f : CompleteLatticeHom Y Z} {g : CompleteLatticeHom M N}
    {p : Point L → X → ℝ≥0∞} {q : Point M → Y → ℝ≥0∞} {r : Point N → Z → ℝ≥0∞}
    (h : Coherent i j p q) (e : Coherent f g q r) : Coherent (f.comp i) (g.comp j) p r := by
  intro x
  filter_upwards [e (i x),(residual_pull g.toBoundedLatticeHom _
    (Relative.proj_gc g)).eventually (h x)] with w hw u
  exact hw.trans u

theorem FrameArrow.preserve_id (D : SamplerData S) : (ident S).Preserves D D := by
  refine ⟨fun _ _ _ => Eventually.of_forall fun _ => rfl,
    fun _ _ => Eventually.of_forall fun _ => rfl,rfl,
    fun _ _ => Eventually.of_forall fun _ => rfl,?_⟩
  have e : rebase (inputs b a Unit) (ident S).y = CompleteLatticeHom.id _ :=
    CompleteLatticeHom.ext fun v => rebase_id _ v
  rw [e]
  exact fun _ => Eventually.of_forall fun _ => rfl

theorem FrameArrow.Preserves.trans {k : FrameArrow S S'} {l : FrameArrow S' S''}
    (h : k.Preserves D D') (g : l.Preserves D' D'') : (k.thenMap l).Preserves D D'' := by
  refine ⟨fun F _ => (h.ground F).trans (g.ground F),
    fun f => (h.position f).trans (g.position f),h.shift.trans g.shift,
    fun C => (h.forward C).trans (g.forward C),?_⟩
  have e : rebase (inputs b a Unit) (k.thenMap l).y =
      (rebase _ l.y).comp (rebase _ k.y) :=
    CompleteLatticeHom.ext fun v => (rebase_comp _ _ _ v).symm
  rw [e]
  exact h.reverse.trans g.reverse

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
