import Formalizations.UniversalNull.CategoryAction

/-! Disjoint open components of ordinary forests. A restriction to one
component is a complete homomorphism, even when it has a kernel. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

variable {I : Type u} {C : I → Type u} [∀ i, TopologicalSpace (C i)]


def Atlas {I : Type u} (C : I → Type u) := Σ i, World (C i)

instance atlasTop : TopologicalSpace (Atlas C) := inferInstanceAs (TopologicalSpace (Σ i, World (C i)))
instance atlasMeas : MeasurableSpace (Atlas C) := borel _
instance atlasBorel : BorelSpace (Atlas C) := ⟨rfl⟩

def Atlas.inc (i : I) : OpenArrow (World (C i)) (Atlas C) :=
  ⟨Sigma.mk (β := fun j => World (C j)) i,continuous_sigmaMk (σ := fun j => World (C j)) (i := i),
    isOpenMap_sigmaMk (σ := fun j => World (C j)) (i := i)⟩

theorem Atlas.isOpen {U : Set (Atlas C)} :
    IsOpen U ↔ ∀ i, IsOpen ((Atlas.inc i).map ⁻¹' U) :=
  isOpen_sigma_iff (σ := fun j => World (C j)) (s := U)

theorem Atlas.cases {P : Atlas C → Prop} (h : ∀ i x, P ((Atlas.inc i).map x)) (x : Atlas C) :
    P x := by obtain ⟨i,x⟩ := x; exact h i x

def Atlas.motion (C : I → Type u) [∀ i, TopologicalSpace (C i)] : SpaceAction (Atlas C) where
  run g x := (Atlas.inc x.1).map (g • x.2)
  one := by rintro ⟨i,x⟩; exact congrArg (Atlas.inc i).map (one_smul Move x)
  mul := by rintro g h ⟨i,x⟩; exact congrArg (Atlas.inc i).map (mul_smul g h x).symm
  cont g := (continuous_sigma_iff (σ := fun j => World (C j))).mpr fun i => (Atlas.inc i).cont.comp (continuous_move g)

variable [∀ i, CompactSpace (C i)]

instance atlasBaire : BaireSpace (Atlas C) where
  baire_property E op dense := by
    rw [dense_iff_inter_open]
    intro U ho ne
    obtain ⟨⟨i,x⟩,hx⟩ := ne
    let d : OpenArrow (World (C i)) (Atlas C) := Atlas.inc i
    have e (n) : Dense (d.map ⁻¹' E n) := by
      rw [dense_iff_inter_open]
      intro V k l
      obtain ⟨_,⟨v,hv,rfl⟩,m⟩ := (dense n).inter_open_nonempty _ (d.op V k) (l.image d.map)
      exact ⟨v,hv,m⟩
    obtain ⟨v,hv,m⟩ := (dense_iInter_of_isOpen (fun n => (op n).preimage d.cont) e).inter_open_nonempty
      _ (ho.preimage d.cont) ⟨x,hx⟩
    exact ⟨_,hv,mem_iInter.mpr fun n => mem_iInter.mp m n⟩

theorem Atlas.detects {x : CatBA (Atlas C)} (ne : x ≠ ⊥) :
    ∃ i, (Atlas.inc i).up x ≠ ⊥ := by
  obtain ⟨_,h,⟨⟨i,z⟩,hz⟩,rfl⟩ := region_dense x ne
  exact ⟨i,(region_ne (h.preimage (Atlas.inc i).cont)).mpr ⟨z,hz⟩⟩

def rawForest (Z : Type u) [TopologicalSpace Z] : SpaceAction (World Z) where
  run g x := g • x
  one := one_smul _
  mul g h x := (mul_smul g h x).symm
  cont := continuous_move

theorem Atlas.inc_action (i : I) (g : Move) (x : CatBA (Atlas C)) :
    (Atlas.inc i).up ((Atlas.motion C).act.map g x) =
      (rawForest (C i)).act.map g ((Atlas.inc i).up x) :=
  ((rawForest (C i)).comm (Atlas.motion C) (Atlas.inc i) (fun _ _ => rfl) g x).symm


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb ha

theorem raw_compress (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] :
    Compresses (law b a) (rawForest Z).act := by
  apply compresses_of_boxes (Z := Z) b a hb ha
  intro v ne
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense v ne
  obtain ⟨q,hq,sub⟩ := h x hx
  refine ⟨q,region q.isOpen,(region_ne q.isOpen).mpr ⟨_,hq⟩,region_mono _ _ sub,?_⟩
  intro g hg
  rw [SpaceAction.map_open]
  exact region_eq _ _ (preserves_box q g hg)

theorem Atlas.compress : Compresses (law b a) (Atlas.motion C).act := by
  intro L reg v nv ε pos
  obtain ⟨i,n⟩ := Atlas.detects nv
  obtain ⟨k,d,hd,sd,loss,ok⟩ := raw_compress b a hb ha _ L reg _ n ε pos
  refine ⟨k,d,hd,sd,loss,?_⟩
  intro no
  apply ok
  rw [← return_lift _ _ _ (Atlas.inc i).up (Atlas.inc_action i),no,BotHomClass.map_bot]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
