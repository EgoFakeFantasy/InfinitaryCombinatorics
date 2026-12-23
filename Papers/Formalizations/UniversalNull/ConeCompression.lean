import Formalizations.UniversalNull.LocalizedExchanges
import Formalizations.UniversalNull.PairOrbit
import Formalizations.UniversalNull.BirthForward

/-! Compression on the forcing completion of the open forest,
and on the same forest with a fixed complete factor. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing

variable {P : Type*} [Preorder P]

theorem agrees_on_cones (f h : Completion P ≃o Completion P)
    (e : ∀ p, f (cone p) = h (cone p)) (x : Completion P) : f x = h x := by
  have le (s t : Completion P ≃o Completion P)
      (a : ∀ p, s (cone p) = t (cone p)) : s x ≤ t x := by
    rw [← s.le_symm_apply]
    apply (cone_span x).2
    rintro _ ⟨l,p,rfl⟩
    rw [s.le_symm_apply,a]
    exact t.monotone l
  exact le_antisymm (le f h e) (le h f fun p => (e p).symm)

theorem cone_dynamics (e : Move → P ≃o P) (one : ∀ p, e 1 p = p)
    (mul : ∀ g h p, e g (e h p) = e (g*h) p) :
    ∃ α : Dynamics (Completion P), ∀ g p, α.map g (cone p) = cone (e g p) := by
  choose f hf using fun g => lift_cones (e g)
  refine ⟨⟨f,?_,?_⟩,hf⟩
  · exact agrees_on_cones (f 1) (OrderIso.refl _) fun p => by rw [hf,one]; rfl
  intro g h
  apply agrees_on_cones ((f h).trans (f g)) (f (g*h))
  intro p
  change f g (f h (cone p)) = _
  rw [hf,hf,hf,mul]

variable {Z T : Type u} [TopologicalSpace Z] [CompleteBooleanAlgebra T]

def moveOpen (g : Move) : Birth.OpenPos Z ≃o Birth.OpenPos Z where
  toFun p := ⟨(fun x => g⁻¹ • x) ⁻¹' p.val,p.property.1.preimage (continuous_move g⁻¹),by
    obtain ⟨x,h⟩ := p.property.2
    exact ⟨g • x,by simpa using h⟩⟩
  invFun p := ⟨(fun x => g • x) ⁻¹' p.val,p.property.1.preimage (continuous_move g),by
    obtain ⟨x,h⟩ := p.property.2
    exact ⟨g⁻¹ • x,by simpa using h⟩⟩
  left_inv p := Subtype.ext (by ext; simp)
  right_inv p := Subtype.ext (by ext; simp)
  map_rel_iff' := by
    intro p q
    constructor
    · intro h x hx
      have k : g⁻¹ • (g • x) ∈ q.val :=
        h (show g⁻¹ • (g • x) ∈ p.val by simpa using hx)
      simpa using k
    exact fun h => preimage_mono h

theorem preserves_box (q : Box Z) (g : Move) (h : Preserves q g) :
    (fun x => g⁻¹ • x) ⁻¹' q.region = q.region := by
  ext x
  change (∀ y : Input, x.val ((g⁻¹)⁻¹ • y) ∈ q.row y) ↔ ∀ y, x.val y ∈ q.row y
  rw [inv_inv]
  constructor
  · intro p y
    have e := p (g⁻¹ • y)
    rw [← h (g⁻¹ • y),smul_inv_smul] at e
    exact e
  intro p y
  rw [← h y]
  exact p _

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb ha

theorem open_compression (Z : Type u) [TopologicalSpace Z] :
    ∃ α : Dynamics (Completion (Birth.OpenPos Z)), Compresses (law b a) α ∧
      ∀ g p, α.map g (cone p) = cone (moveOpen g p) := by
  obtain ⟨α,h⟩ := cone_dynamics (P := Birth.OpenPos Z) moveOpen
    (fun p => Subtype.ext (by ext; simp [moveOpen]))
    (fun g k p => Subtype.ext (by ext; simp [moveOpen,mul_smul]))
  refine ⟨α,compresses_of_boxes (Z := Z) b a hb ha α ?_,h⟩
  intro v ne
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ ne
  obtain ⟨_,⟨q,rfl,hq⟩,sub⟩ := basic_dense _ p.property.1 p.property.2
  let r : Birth.OpenPos Z := ⟨q.region,q.isOpen,hq⟩
  refine ⟨q,cone r,cone_pos _,(cone_mono (show r ≤ p from sub)).trans le,?_⟩
  intro g hg
  rw [h,show moveOpen g r = r from Subtype.ext (preserves_box q g hg)]

theorem pair_compression (Z T : Type u) [TopologicalSpace Z] [CompleteBooleanAlgebra T] :
    ∃ α : Dynamics (Birth.Algebra Z T), Compresses (law b a) α ∧
      ∀ g p, α.map g (cone p) = cone (Birth.movePair g⁻¹ p) := by
  obtain ⟨α,h⟩ := cone_dynamics (P := Birth.Pair Z T) (fun g => Birth.movePair g⁻¹)
    (fun p => Subtype.ext (Prod.ext (by ext; simp [Birth.movePair]) rfl))
    (fun g k p => Subtype.ext (Prod.ext (by ext; simp [Birth.movePair,mul_smul]) rfl))
  refine ⟨α,compresses_of_boxes (Z := Z) b a hb ha α ?_,h⟩
  intro v ne
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ ne
  obtain ⟨_,⟨q,rfl,hq⟩,sub⟩ := basic_dense _ p.property.1 p.property.2.1
  let r : Birth.Pair Z T := ⟨(q.region,p.val.2),q.isOpen,hq,p.property.2.2⟩
  refine ⟨q,cone r,cone_pos _,(cone_mono (show r ≤ p from ⟨sub,le_rfl⟩)).trans le,?_⟩
  intro g hg
  rw [h,show Birth.movePair g⁻¹ r = r from Subtype.ext (Prod.ext (preserves_box q g hg) rfl)]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
