import InfinitaryCombinatorics.Constructible.MorassTwoLargeAtlas
import InfinitaryCombinatorics.Constructible.MorassTwoRankCompletion

/-! # The order type of the coded predecessors of a path

An ambient drawing can have paths not coded by the model. Count
precisely the predecessors with a code. The isomorphism witnessing
the order type need not itself be internal for the reverse implication.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


namespace Drawing
variable {C : Drawing E D H θ} {p : C.native.Path} {m : M.Domain}

def Predecessors (C : Drawing E D H θ) (p : C.native.Path) :=
  {q : C.native.Path // (∃ n, C.ReadsPath n q) ∧ q.Below p}

def Precedes (x y : C.Predecessors p) : Prop := x.val.Below y.val

def HasPosition (C : Drawing E D H θ) (p : C.native.Path) (B : E.Axis.{u}) : Prop :=
  Nonempty ((· < · : B.ToType → B.ToType → Prop) ≃r
    (Precedes : C.Predecessors p → _ → Prop))

theorem ReadsPath.hasPosition (read : C.ReadsPath m p) {B : E.Axis.{u}}
    (h : Position_d D (E.val H) m (E.val B)) : C.HasPosition p B := by
  obtain ⟨P,T,w,b,mp⟩ := h
  have a := b.listing E.zf
  have get (i : B.ToType) :
      ∃ q : C.Predecessors p, ∃ n, C.ReadsPath n q.val ∧ Rd_entry_d n (E.point i) T := by
    obtain ⟨n,v⟩ := a.from_rank (b.2.1.transitive _ (a.mem mp) _ (E.point_mem i))
    obtain ⟨q,r⟩ := C.read_path (a.col v)
    exact ⟨⟨q,⟨n,r⟩,(r.below_iff read).mp ((a.lt v mp).mpr (E.point_mem i))⟩,n,r,v⟩
  choose f n r hit using get
  have inj : Function.Injective f := by
    intro i j e
    have t : n i = n j := ((r i).eq_iff (r j)).mpr (congrArg Subtype.val e)
    exact E.point_inj (Transitions.value_unique b.2.2.1 (t ▸ hit i) (hit j))
  have onto : Function.Surjective f := by
    rintro ⟨q,⟨k,s⟩,l⟩
    obtain ⟨x,u⟩ := a.get s.write
    obtain ⟨i,rfl⟩ := E.points (H := B) ((a.lt u mp).mp ((s.below_iff read).mpr l))
    exact ⟨i,Subtype.ext (((r i).eq_iff s).mp (b.2.2.2.2.1 _ _ _ (hit i) u))⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj,onto⟩,?_⟩⟩
  intro i j
  exact ((r i).below_iff (r j)).symm.trans ((a.lt (hit i) (hit j)).trans E.point_lt)

end Drawing

namespace Universe
variable {α β γ ξ : Ordinal.{u}} {D m : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis β) (inner.axis γ)} {p : C.native.Path}

theorem path_position_in_L_iff (h : RegularInL β) (r : C.ReadsPath m p) :
    Position_d D (inner.val β) m (inner.val ξ) ↔ C.HasPosition p (inner.axis ξ) := by
  refine ⟨fun v => r.hasPosition v,?_⟩
  rintro ⟨f⟩
  obtain ⟨P,T,w,b⟩ := path_book h.base C.rows.stage.diag r.write
  obtain ⟨a,v⟩ := (b.listing innerZF).get r.write
  obtain ⟨δ,rfl⟩ := inner_ordinals (b.2.1.mem ((b.listing innerZF).mem v))
  have k : Position_d D (inner.val β) m (inner.val δ) := ⟨P,T,w,b,v⟩
  obtain ⟨g⟩ := r.hasPosition (B := inner.axis δ) k
  have eq : typeLT ξ.ToType = typeLT δ.ToType := Ordinal.type_eq.mpr ⟨f.trans g.symm⟩
  rw [type_toType,type_toType] at eq
  exact eq.symm ▸ k

end Universe
end InfinitaryCombinatorics.Constructible
