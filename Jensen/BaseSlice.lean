import BaseStock

/-! # Restriction to a lower level

The base closure restricts to any earlier level. Presence of the
level itself also activates the full top schedule there and permits
evaluation of every name with parameters in the restriction. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

set_predicate Slice_d / slice_m (X U Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ X ∧ x ∈ U⟫

theoremₛ slice_ex (Z : M.Models ZF) (X U : M.Domain) : ∃ Y, Slice_d X U Y := by
  obtainₛ Y, r := ⟪x ∈ X | x ∈ U⟫
  exact ⟨Y,r⟩

theoremₛ Slice_d.left (h : Slice_d X U Y) : M.MemberSubset Y X :=
  fun _ m => ((h _).mp m).1

theoremₛ Slice_d.right (h : Slice_d X U Y) : M.MemberSubset Y U :=
  fun _ m => ((h _).mp m).2

theoremₛ Slice_d.mono (h : Slice_d X U Y) (g : Slice_d T U V)
    (s : M.MemberSubset X T) : M.MemberSubset Y V :=
  fun x m => (g x).mpr ⟨s _ (h.left _ m),h.right _ m⟩

theoremₛ Slice_d.eq (h : Slice_d X U Y) (Z : M.Models ZF) (xu : M.MemberSubset X U) :
    Y = X := sub_eq Z h.left fun x m => (h x).mpr ⟨m,xu x m⟩

theoremₛ Slice_d.unique (h : Slice_d X U Y) (Z : M.Models ZF) (g : Slice_d X U T) :
    Y = T := Z.1.eq_of_same_members _ _ fun x => (h x).trans (g x).symm

theoremₛ Floor_d.slice (h : Floor_d (pairs Z) ω V X) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (sub : M.MemberSubset U V) (cut : Slice_d X U Y) :
    Floor_d (pairs Z) ω U Y := by
  refine ⟨fun x m => (cut _).mpr ⟨h.1 _ m,(l.stage hw).2.2.1 _ m⟩,?_⟩
  intro n nw _ _ _ _ _ _ _ z k u
  exact (cut z).mpr ⟨h.2 _ nw _ _ _ _ _ _ _ z (k.mono cut.left) (u.mono sub),u.bound hw l⟩

theoremₛ Floor_d.decode (h : Floor_d (pairs Z) ω U X) (hw : M.IsOmega ω)
    (mx : M.mem m X) (t : Born_d (pairs Z) ω U m V N i x y) :
    M.mem V X ∧ M.mem i X ∧ M.mem x X ∧ M.mem y X := by
  obtain ⟨n,_,nw⟩ := hw.1.1
  have k : Inputs_d X m m m m m m m := ⟨mx,mx,mx,mx,mx,mx,mx⟩
  have r z (a : z = V ∨ z = i ∨ z = x ∨ z = y) : M.mem z X :=
    h.2 _ nw _ _ _ _ _ _ _ _ k (.inr (.inr ⟨_,_,_,_,_,t,a⟩))
  exact ⟨r _ (.inl rfl),r _ (.inr (.inl rfl)),r _ (.inr (.inr (.inl rfl))),
    r _ (.inr (.inr (.inr rfl)))⟩

theoremₛ Floor_d.eval (h : Floor_d (pairs Z) ω U X) (hw : M.IsOmega ω)
    (g : Under_d (pairs Z) ω U V N) (vx : M.mem V X)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X) (r : Name_d V w i x y) :
    M.mem w X := by
  obtain ⟨_,_,nw⟩ := hw.1.1
  have k : Inputs_d X V i x y i x y := ⟨vx,ix,xx,yx,ix,xx,yx⟩
  exact h.2 _ nw _ _ _ _ _ _ _ _ k (.inr (.inl ⟨N,g,r⟩))

theoremₛ Floor_d.replay (h : Floor_d (pairs Z) ω U X)
    (g : Under_d (pairs Z) ω U V N) (vx : M.mem V X) (nw : M.mem n ω)
    (f : Inputs_d X V i x y k a b) (s : Inputs_d V i i x y k a b)
    (r : Act_d V N n i x y k a b z) : M.mem z X :=
  h.2 _ nw _ _ _ _ _ _ _ _ ⟨vx,f.2⟩ (.inl ⟨N,g,s,r⟩)

theoremₛ Floor_d.full (h : Floor_d (pairs Z) ω U X)
    (g : Under_d (pairs Z) ω U V N) (vx : M.mem V X) (cut : Slice_d X V Y) :
    Prepared_d V N Y ω := by
  intro n nw i ih x xh y yh k kh a ah b bh z r
  have f : Inputs_d Y i i x y k a b := ⟨ih,ih,xh,yh,kh,ah,bh⟩
  exact (cut z).mpr ⟨h.replay g vx nw ⟨vx,(f.mono cut.left).2⟩ (f.mono cut.right) r,r.bound⟩

theoremₛ Floor_d.activate (h : Floor_d (pairs Z) ω U X) (hw : M.IsOmega ω)
    (g : Under_d (pairs Z) ω U V N) (vx : M.mem V X)
    (a : Agenda_d (pairs Z) ω V N E) : Shut_d E X := by
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  have o := g.well hw
  have closed := (a.closed hw o cut.right).mpr (h.full g vx cut)
  intro e ee p q r px
  have pv := ((a.grid hw o).stock.read ee r).1
  exact sub_comp (closed e ee p q r (fun z m => (cut _).mpr ⟨px z m,pv z m⟩)) cut.left


end InfinitaryCombinatorics.Jensen.Fine
