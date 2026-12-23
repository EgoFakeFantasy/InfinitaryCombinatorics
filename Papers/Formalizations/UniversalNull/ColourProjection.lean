import Formalizations.UniversalNull.LabelColours
import Formalizations.UniversalNull.FixedPresentation

/-! Finite observations are open quotients. Smaller observations factor
through larger ones without any choice of representatives in a fibre. -/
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
variable (s : Finset T)


def observedBox (r : Point R) (q : Box (Point T)) : Box (paletteSet f s (palIndex f s r)) where
  row y := {c | ∃ z, rootOf f z = r ∧ colour s z = c.val ∧ z ∈ q.row y}
  cl _ := isClopen_discrete _
  width := q.width
  depth := q.depth
  away y h := by
    rw [q.away y h]
    apply eq_univ_of_forall
    intro c
    obtain ⟨z,a,k⟩ := (palette_iff f s r c.val).mp c.property
    exact ⟨z,a,k,trivial⟩
  const y z h := by rw [q.const y z h]

theorem observe_open : IsOpenMap (observe f s) := by
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,q,⟨ha,hq⟩,sub⟩ := h _ hx
  let m := Atlas.inc (C := paletteSet f s) (palIndex f s x.root)
  let p := observedBox f s x.root q
  refine ⟨_,?_,m.op _ p.isOpen,(observe f s x).2,?_,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    have ex (y) : ∃ z, rootOf f z = x.root ∧ colour s z = (w.val y).val ∧ z ∈ q.row y :=
      hw y
    choose z hz eq k using ex
    exact ⟨⟨_,⟨z⟩,hz⟩,sub ⟨ha,k⟩,observe_ext f s _ _ rfl eq⟩
  exact fun y => ⟨_,x.agree y,rfl,hq y⟩

def observeArrow : OpenArrow (Grove f) (Observations f s) :=
  ⟨observe f s,observe_cont f s,observe_open f s⟩

abbrev earlyBA := CatBA (Observations f s)

def earlyMap : CompleteLatticeHom (earlyBA f s) (GroveBA f) := (observeArrow f s).up

theorem early_inj : Function.Injective (earlyMap f s) :=
  (observeArrow f s).inj (observe_surj f s)

theorem early_action (g : Move) (v : earlyBA f s) :
    earlyMap f s ((Atlas.motion (paletteSet f s)).act.map g v) =
      (Grove.motion f).act.map g (earlyMap f s v) :=
  ((Grove.motion f).comm (Atlas.motion _) (observeArrow f s) (fun _ _ => rfl) g v).symm

variable {s} {t : Finset T}

def restrictColour (le : s ⊆ t) (c : Colours t) : Colours s :=
  fun i => c ⟨i.val,le i.property⟩

theorem palette_mono (le : s ⊆ t) (r : Point R) :
    palette f s r = restrictColour le '' palette f t r := by
  rw [palette,palette,image_image]
  rfl

theorem observe_mono (le : s ⊆ t) (x z : Grove f)
    (e : observe f t x = observe f t z) : observe f s x = observe f s z := by
  apply observe_ext
  · change palette f s x.root = palette f s z.root
    rw [palette_mono f le,palette_mono f le]
    exact congrArg (fun p : Observations f t => restrictColour le '' p.1.val) e
  intro y
  exact congrArg (fun p : Observations f t => restrictColour le (obsColour f t p y)) e

theorem early_nested (le : s ⊆ t) :
    ∃ l : CompleteLatticeHom (earlyBA f s) (earlyBA f t), (earlyMap f t).comp l = earlyMap f s := by
  have sub (v : earlyBA f s) : earlyMap f s v ∈ range (earlyMap f t) := by
    obtain ⟨U,h,rfl⟩ := region_rep v
    refine ⟨region (observe_open f t _ (h.preimage (observe_cont f s))),?_⟩
    apply region_eq ((observe_open f t _ (h.preimage (observe_cont f s))).preimage
      (observe_cont f t)) (h.preimage (observe_cont f s))
    ext x
    constructor
    · rintro ⟨z,hz,k⟩
      exact (show observe f s x ∈ U by rw [← observe_mono f le z x k]; exact hz)
    intro hx
    exact ⟨x,hx,rfl⟩
  exact ⟨factorColumn _ _ (early_inj f t) sub,CompleteLatticeHom.ext
    (factor_comm _ _ (early_inj f t) sub)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
