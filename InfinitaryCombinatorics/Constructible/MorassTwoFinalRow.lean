import InfinitaryCombinatorics.Constructible.MorassTwoInductiveLaws
import InfinitaryCombinatorics.Constructible.MorassTwoInternal
import MorassTwoLastTable

/-! # Exact codes for the assembled family

Every represented terminal embedding has the indicated three-factor
form. Conversely the cancellation lemma codes its bounded factor, so
the two compositions return a code in the set used for the final row.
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

namespace Drawing.ReadsFamily

private theorem to_coe {α : Type u} [LinearOrder α] {x y : WithTop α} (h : x < y) :
    ∃ i : α, (↑i : WithTop α) = x :=
  WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)

variable {C : Drawing E D H θ} {J : E.Axis.{u}} [OrderTop H.ToType]
variable {S : Stages C.native J.ToType} {U V K W T F m : M.Domain} {i : J.ToType}
variable (B : C.ReadsFamily U S.θ S.F)
variable (A : Atlas_d D U V (E.val J) (E.point (⊤ : H.ToType)))
include B A

theorem room (l : M.IsLimitOrdinal (E.point (⊤ : H.ToType))) {a : M.Domain}
    (h : Repeated_d D U V (E.val J) (E.point (⊤ : H.ToType)) a) :
    (B.coordAtlas A).Room := by
  obtain ⟨o,ot,rfl⟩ := E.below h.1
  refine ⟨E.no_last l,o,ot,?_⟩
  rintro y oy i x ⟨p,hp⟩
  obtain ⟨_,u,_⟩ := B.piece hp
  obtain ⟨_,_,yz,q⟩ := h.2 _ (E.point_mem i) _ _ _ u (E.point_lt.mpr oy)
  obtain ⟨_,z,eq,rfl,t,ht,_⟩ := B.read_piece q
  obtain rfl := E.point_inj eq
  exact ⟨z,E.point_lt.mp yz,t,ht⟩

theorem read_terminal (u : Terminal_d D U V (E.val J) (E.point (⊤ : H.ToType))
    (E.point i) (E.point (S.θ i)) m) :
    ∃ f ∈ (B.coordAtlas A).terminal i, C.Reads m f := by
  obtain ⟨e,_,jk,ij,_,_,_,_,_,_,_,_,c,p,b,t,r,h,g⟩ := u
  obtain ⟨j,rfl⟩ := E.points jk
  obtain rfl := B.width c
  obtain ⟨x,y,rfl,rfl,P,hP,L⟩ := B.read_piece p
  obtain ⟨d,Q⟩ := C.read_embedding b.2.1
  obtain ⟨v,R,hv⟩ := C.read_across t
  have w := (B.bounded_iff (E.point_lt.mp ij) Q).mp b
  exact ⟨_,⟨j,E.point_lt.mp ij,x,y,P,hP,d,w,v,hv,rfl⟩,Q.compose (L.compose R r.fn h) e.fn g⟩

theorem encode_terminal (bound : Space D (E.val H) W K)
    {f} (h : f ∈ (B.coordAtlas A).terminal i) :
    ∃ m, M.mem m K ∧ Terminal_d D U V (E.val J) (E.point (⊤ : H.ToType))
      (E.point i) (E.point (S.θ i)) m ∧ C.Reads m f := by
  obtain ⟨j,ij,x,y,p,hp,d,w,v,hv,rfl⟩ := h
  obtain ⟨_,c⟩ := B.cell j
  obtain ⟨n,s,P⟩ := B.piece hp
  obtain ⟨a,Q⟩ := B.code_bounded ij w
  obtain ⟨b,R⟩ := C.code_across hv
  obtain ⟨r,L,t⟩ := P.product R
  obtain ⟨m,mk,e,z⟩ := bound.multiply C.rows.stage (E.point_mem (S.θ i))
    (E.point_mem (⊤ : H.ToType)) Q.embedding L.embedding
  exact ⟨m,mk,⟨e,_,E.point_mem j,E.point_lt.mpr ij,_,_,_,_,n,a,b,r,c,s,
    (B.bounded_iff ij Q).mpr w,R.across_iff.mpr hv,L.embedding,t,z⟩,Q.compose L e.fn z⟩

variable [NoMaxOrder J.ToType] [S.Lifting] [S.Separation] [Preimages C.native]

/-- Copying the proper stages and putting the terminal graph at the new
endpoint represents the entire native assembly on the extended axis. -/
theorem terminal_table (room : (B.coordAtlas A).Room) (bound : Space D (E.val H) W K)
    (L : LastTable D U V (E.val J) (E.point (⊤ : H.ToType)) K F T)
    {w} (s : M.SuccessorOf w (E.val J)) :
    let R := (B.coordAtlas A).assemble room C.rows_nonempty
    C.ReadsFamily (J := E.extend J s) T R.θ R.F := by
  refine ⟨L.table E.zf B.table s,?_,?_,?_,?_⟩
  · intro i
    cases i using WithTop.recTopCoe with
    | top => exact ⟨F,L.add.last⟩
    | coe i =>
      obtain ⟨v,c⟩ := B.cell i
      exact ⟨v,(L.add.1 _ (E.point_mem i) _ _).mpr c⟩
  · intro i
    cases i using WithTop.recTopCoe with
    | top =>
      obtain ⟨a,l,_⟩ := room.bound
      exact ⟨a,l⟩
    | coe i => exact B.positive i
  · intro i j m v
    have l : (i : WithTop J.ToType) < j := E.point_lt.mp v.1
    obtain ⟨i,rfl⟩ := to_coe (α := J.ToType) l
    cases j using WithTop.recTopCoe with
    | top =>
      obtain ⟨_,c⟩ := B.cell i
      exact B.read_terminal A (((L.top B.table (E.point_mem i) c).mp v).2)
    | coe j => exact B.get ((L.before (E.point_mem j)).mp v)
  intro i j f ij hf
  have l : (i : WithTop J.ToType) < j := ij
  obtain ⟨i,rfl⟩ := to_coe (α := J.ToType) l
  cases j using WithTop.recTopCoe with
  | top =>
    obtain ⟨_,c⟩ := B.cell i
    obtain ⟨m,mk,p,q⟩ := B.encode_terminal A bound (i := i) hf
    exact ⟨m,(L.top B.table (E.point_mem i) c).mpr ⟨mk,p⟩,q⟩
  | coe j =>
    obtain ⟨m,p,q⟩ := B.put (WithTop.coe_lt_coe.mp ij) hf
    exact ⟨m,(L.before (E.point_mem j)).mpr p,q⟩

end Drawing.ReadsFamily
end InfinitaryCombinatorics.Constructible
