import BaseSpan

/-! # Characterization of closed subsets of a successor

A closed subset either stays in the old carrier, or is exactly
the span of a subset closed under both the old stock and its full
schedule. Conversely this span is closed and has precisely the
prescribed old part. -/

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

theoremₛ Inputs_d.cut (h : Inputs_d X m i x y k a b)
    (g : Inputs_d V i i x y k a b) (sub : M.MemberSubset V U) (cut : Slice_d X U Y) :
    Inputs_d Y i i x y k a b := by
  obtain ⟨_,ix,xx,yx,kx,ax,bx⟩ := h
  obtain ⟨_,iu,xu,yu,ku,au,bu⟩ := g.mono sub
  have iy := (cut i).mpr ⟨ix,iu⟩
  exact ⟨iy,iy,(cut _).mpr ⟨xx,xu⟩,(cut _).mpr ⟨yx,yu⟩,(cut _).mpr ⟨kx,ku⟩,
    (cut _).mpr ⟨ax,au⟩,(cut _).mpr ⟨bx,bu⟩⟩

theoremₛ Span_d.closed (h : Span_d U Y X) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (step : Next_d U V) (yu : M.MemberSubset Y U)
    (cl : Floor_d (pairs Z) ω U Y) (full : Prepared_d U L Y ω) :
    Floor_d (pairs Z) ω V X := by
  have cut := h.slice hw l cl.1 yu full
  have tr := l.tr hw
  have a := full.all Z hw tr (l.well hw) yu
  have ux := h.marker Z hw cl.1
  refine ⟨sub_comp cl.1 cut.left,?_⟩
  intro n nw m i x y k c b z t r
  rcases r with ⟨N,u,p,g⟩|⟨N,u,g⟩|⟨W,N,d,e,f,⟨u,out,q⟩,s⟩
  · rcases u.split l hw step with old|⟨rfl,rfl⟩
    · have v := t.cut p (tr _ old.1) cut
      have my := (cut m).mpr ⟨t.1,old.1⟩
      exact cut.left _ (cl.replay old my nw ⟨my,v.2⟩ p g)
    exact cut.left _ ((full _ nw).apply (t.cut p (sub_id _) cut) g)
  · obtain ⟨mx,ix,xx,yx,_⟩ := t
    rcases u.split l hw step with old|⟨rfl,rfl⟩
    · have my := (cut m).mpr ⟨mx,old.1⟩
      have sub := tr _ old.1
      exact cut.left _ (cl.eval hw old my ((cut _).mpr ⟨ix,sub _ g.1⟩)
        ((cut _).mpr ⟨xx,sub _ g.2.1⟩) ((cut _).mpr ⟨yx,sub _ g.2.2.1⟩) g)
    exact (h z).mpr ⟨i,(cut _).mpr ⟨ix,g.1⟩,x,(cut _).mpr ⟨xx,g.2.1⟩,
      y,(cut _).mpr ⟨yx,g.2.2.1⟩,g.2.2.2⟩
  · have all : M.mem W X ∧ M.mem d Y ∧ M.mem e Y ∧ M.mem f Y := by
      rcases u.split l hw step with old|⟨rfl,rfl⟩
      · have mu := old.draw hw l q.1
        obtain ⟨wy,g⟩ := cl.decode hw ((cut m).mpr ⟨t.1,mu⟩) ⟨old,out,q⟩
        exact ⟨cut.left _ wy,g⟩
      exact ⟨ux,h.coords a t.1 q⟩
    rcases s with rfl|rfl|rfl|rfl
    · exact all.1
    · exact cut.left _ all.2.1
    · exact cut.left _ all.2.2.1
    exact cut.left _ all.2.2.2

theoremₛ floor_successor (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L)
    (step : Next_d U V) (xv : M.MemberSubset X V) (cut : Slice_d X U Y) :
    Floor_d (pairs Z) ω V X ↔ Floor_d (pairs Z) ω U Y ∧
      (M.MemberSubset X U ∨ (Prepared_d U L Y ω ∧ Span_d U Y X)) := by
  classical
  constructor
  · intro h
    refine ⟨h.slice hw l (step.sub Z hw (l.stage hw)) cut,?_⟩
    by_cases ux : M.mem U X
    · exact .inr ⟨h.full (l.under (step.mem Z hw (l.stage hw))) ux cut,h.span hw l step ux xv cut⟩
    exact .inl (h.no_marker hw l step ux xv)
  rintro ⟨g,u|⟨p,b⟩⟩
  · obtain rfl := cut.eq Z u
    exact g.lift hw l u V
  exact b.closed hw l step cut.right g p

theoremₛ base_extension (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L)
    (step : Next_d U V) (yu : M.MemberSubset Y U) (cl : Floor_d (pairs Z) ω U Y)
    (full : Prepared_d U L Y ω) : ∃ X, M.MemberSubset X V ∧ Floor_d (pairs Z) ω V X ∧
      Span_d U Y X ∧ Slice_d X U Y := by
  obtain ⟨X,s⟩ := span_ex Z U Y
  exact ⟨X,s.sub step yu,s.closed hw l step yu cl full,s,s.slice hw l cl.1 yu full⟩


end InfinitaryCombinatorics.Jensen.Fine
